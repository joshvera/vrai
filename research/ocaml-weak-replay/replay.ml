(* Replays the two weak-slot schedules from research/ocaml-weak-slot on a
   real OCaml 5.4.0 runtime built with the test-only pause hook.

   Domain D0 owns the weak array (it allocated it, so its GC sweeps it).
   Domain D1 is the only domain that calls Weak on it. D0 arms the hook and
   runs Gc.full_major; the GC pauses between reading the slot and writing it.
   D1 then runs one Weak.set and releases the GC.

   Usage: replay (sweep | mark | sweep-control | mark-control)
   Prints one line: RESULT <mode> <verdict> site=<n>, exit 0 for OK,
   1 for a wrong get, 2 when the GC never reached the paused store. *)

external arm : 'a Weak.t -> int -> unit = "caml_weak_test_arm"
external state : unit -> int = "caml_weak_test_state" [@@noalloc]
external hit : unit -> int = "caml_weak_test_hit" [@@noalloc]
external release : unit -> unit = "caml_weak_test_release" [@@noalloc]
external finish : unit -> unit = "caml_weak_test_finish" [@@noalloc]

let sweep_dead = 1
let mark_forward = 2
let sweep_forward = 4

(* D1: wait for the GC to pause (state 2) or finish (state 4). In the race
   modes run [set] inside the window; in the controls run nothing there.
   Runs GC slices while it waits, so stop-the-world requests from D0 are
   served and D1's part of each cycle gets done. *)
let mutator ~race set =
  Domain.spawn (fun () ->
      (* D1 does its own share of each cycle, or the cycle cannot end. *)
      while state () = 0 || state () = 1 do ignore (Gc.major_slice 100_000) done;
      if state () = 2 then begin
        if race then set ();
        release ();
        true
      end else false)

let report mode ok paused =
  let verdict, code =
    if not paused then ("NOWINDOW", 2)
    else if ok then ("OK", 0)
    else if String.starts_with ~prefix:"sweep" mode then ("LOST_SET", 1)
    else ("UNSET_RETURNED", 1)
  in
  Printf.printf "RESULT %s %s site=%d\n%!" mode verdict (hit ());
  exit code

(* The slot holds a key that dies before the next cycle. In
   Phase_sweep_ephe, caml_ephe_clean reads it as unmarked and pauses before
   storing caml_ephe_none. D1 stores [Some x]. *)
(* Gc.full_major runs the whole cycle inside a stop-the-world section, where
   D1 cannot run; incremental slices are not stop-the-world. Run slices until
   the hook has paused and been released, or four cycles pass. *)
let drive_gc () =
  let start = (Gc.quick_stat ()).major_collections in
  while state () = 1 && (Gc.quick_stat ()).major_collections < start + 4 do
    ignore (Gc.major_slice 100_000)
  done

(* A key that is promoted to the major heap while held, then dropped. *)
let holder = ref (ref 0)

let[@inline never] with_dead_key () : int ref Weak.t =
  let a = Weak.create 1 in
  let k = ref (Sys.opaque_identity 0) in
  holder := k;
  Weak.set a 0 (Some k);
  Gc.minor ();
  holder := ref 1;
  a

let sweep mode ~race =
  let a = with_dead_key () in
  let x = ref (Sys.opaque_identity 42) in
  let sx = Some x in
  let set () = Weak.set a 0 sx in
  arm a sweep_dead;
  let d1 = mutator ~race set in
  drive_gc ();
  finish ();
  let paused = Domain.join d1 in
  if not race then Weak.set a 0 sx;
  Gc.full_major ();
  let ok = match Weak.get a 0 with Some y -> y == x | None -> false in
  ignore (Sys.opaque_identity sx);
  report mode ok paused

(* The slot holds a forced lazy (a Forward block to a live ref). ephe_mark
   (or caml_ephe_clean) pauses before short-circuiting it to the ref. D1
   stores None. *)
let mark mode ~race =
  let a : Obj.t Weak.t = Weak.create 1 in
  let l = lazy (ref (Sys.opaque_identity 7)) in
  Gc.full_major ();
  ignore (Sys.opaque_identity (Lazy.force l));
  Gc.full_major ();
  Weak.set a 0 (Some (Obj.repr l));
  let set () = Weak.set a 0 None in
  arm a (mark_forward lor sweep_forward);
  let d1 = mutator ~race set in
  drive_gc ();
  finish ();
  let paused = Domain.join d1 in
  if Sys.getenv_opt "REPLAY_DEBUG" <> None then
    Printf.printf "debug after join: %s\n%!"
      (if Option.is_none (Weak.get a 0) then "None" else "Some");
  if not race then Weak.set a 0 None;
  Gc.full_major ();
  let ok = Option.is_none (Weak.get a 0) in
  ignore (Sys.opaque_identity l);
  report mode ok paused

let () =
  match Sys.argv with
  | [| _; "sweep" |] -> sweep "sweep" ~race:true
  | [| _; "sweep-control" |] -> sweep "sweep-control" ~race:false
  | [| _; "mark" |] -> mark "mark" ~race:true
  | [| _; "mark-control" |] -> mark "mark-control" ~race:false
  | _ -> prerr_endline "usage: replay (sweep|mark|sweep-control|mark-control)"; exit 64
