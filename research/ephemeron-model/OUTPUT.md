# Checker transcript

Each command starts at the repository root. The build at Vrai
`7d3b410b9cd6c810dd559f58ace3dce9365797a0` exited 0 with no output.
The local `build` recipe runs the same build.

```console
$ cd spock && cargo +1.97 build --release --locked --bin spock --quiet
```

The expectation check exited 0. The raw check exited 12. Both used the
same four model files at `46ba664a`. Timings and diagnostic quotations
can vary. Spock prints changes after the initial state, so a final get
returning the initial `Empty` leaves the result line implicit.

```console
$ just research/ephemeron-model/check
../../spock/target/release/spock --version
spock 0.15.0 (7d3b410b)
../../spock/target/release/spock check --quiet --workers 1 --no-cache api.spock marking.spock last_visit.spock overlap.spock
..................
🖖 18 models: 18 passed, 0 failed (0.48 s)
```

```console
$ just research/ephemeron-model/raw
../../spock/target/release/spock check --ignore-expect --workers 1 --no-cache api.spock marking.spock last_visit.spock overlap.spock
primitives: ok, 1,405 distinct states, depth 6 (39,341 generated in 0.07 s) 🖖
closure: ok, 1,196 distinct states, depth 7 (1,204 generated in 0.04 s) 🖖
error: invariant State::least is violated
  --> marking.spock:74:8
   |
74 |     fn least(self) -> Bool {
   |        ^^^^^
a shortest behavior to a state that violates it, 3 states:
  1  State::init
       x = Empty
       y = A
       edge = false
       roots = Marks { a: false, b: false, c: false }
       marked = Marks { a: false, b: false, c: false }
       e = Pair { first: Empty, second: A, data: C }
       f = Pair { first: B, second: Empty, data: A }
       phase = Mark
  2  State::next
       marked.c = true
  3  State::next
       phase = SweepE
one_key_suffices: 553 distinct states, depth 3 (555 generated in 0.02 s)
🖖 "Logic is the beginning of wisdom, not the end." — Spock
extra_round: ok, 24 distinct states, depth 7 (32 generated in 0.00 s) 🖖
error: invariant State::backed is violated
  --> last_visit.spock:53:8
   |
53 |     fn backed(self) -> Bool { !self.done() || !self.data_full || self.marked }
   |        ^^^^^^
a shortest behavior to a state that violates it, 7 states:
  1  State::init
       key = OldWhite
       data_full = true
       marked = false
       owner = ReadData
       caller = WaitKey
       op = Replace
  2  State::visit
       owner = ReadKey
  3  State::visit
       owner = Recorded
  4  State::change
       caller = Publish
  5  State::change
       key = NewLive
       caller = Complete
  6  State::visit
       owner = Sweeping
  7  State::visit
       owner = Finished
last_visit: 25 distinct states, depth 7 (31 generated in 0.01 s)
🖖 "This design is highly illogical." — Spock
major_keys: ok, 221 distinct states, depth 10 (339 generated in 0.01 s) 🖖
after_sweep: ok, 63 distinct states, depth 9 (63 generated in 0.01 s) 🖖
after_unlock: ok, 43 distinct states, depth 6 (43 generated in 0.01 s) 🖖
error: invariant State::key_write is violated
  --> overlap.spock:90:8
   |
90 |     fn key_write(self) -> Bool { !self.done() || self.call != SetKey || self.result == Fresh }
   |        ^^^^^^^^^
a shortest behavior to a state that violates it, 10 states:
   1  State::major
        cycle = Major
        survives = false
        call = SetKey
        key = Dead
        data = Rooted
        gc = LookKey
        client = Await
        result = Empty
   2  State::collect
        gc = DropKey
   3  State::invoke
        client = TestKey
   4  State::invoke
        client = ClearKey
   5  State::invoke
        key = Empty
        client = ClearData
   6  State::invoke
        data = Empty
        client = Access
   7  State::invoke
        key = Fresh
        client = Verify
   8  State::collect
        key = Empty
        gc = LookData
   9  State::collect
        gc = Swept
  10  State::invoke
        client = Returned
major_key_store: 221 distinct states, depth 10 (337 generated in 0.01 s)
🖖 "This design is highly illogical." — Spock
error: invariant State::key_write is violated
  --> overlap.spock:90:8
   |
90 |     fn key_write(self) -> Bool { !self.done() || self.call != SetKey || self.result == Fresh }
   |        ^^^^^^^^^
a shortest behavior to a state that violates it, 10 states:
   1  State::weak
        cycle = Major
        survives = false
        call = SetKey
        key = Dead
        data = Empty
        gc = LookKey
        client = Await
        result = Empty
   2  State::collect
        gc = DropKey
   3  State::invoke
        client = TestKey
   4  State::invoke
        client = ClearKey
   5  State::invoke
        key = Empty
        client = ClearData
   6  State::invoke
        client = Access
   7  State::invoke
        key = Fresh
        client = Verify
   8  State::collect
        key = Empty
        gc = LookData
   9  State::collect
        gc = Swept
  10  State::invoke
        client = Returned
weak_key_store: 28 distinct states, depth 10 (42 generated in 0.01 s)
🖖 "Highly illogical." — Spock
error: invariant State::data_read is violated
  --> overlap.spock:91:8
   |
91 |     fn data_read(self) -> Bool {
   |        ^^^^^^^^^
a shortest behavior to a state that violates it, 5 states:
  1  State::major
       cycle = Major
       survives = false
       call = GetData
       key = Dead
       data = Rooted
       gc = LookKey
       client = TestKey
       result = Empty
  2  State::collect
       gc = DropKey
  3  State::collect
       key = Empty
       gc = LookData
  4  State::invoke
       client = Access
  5  State::invoke
       client = Returned
       result = Rooted
major_data_load: 107 distinct states, depth 5 (131 generated in 0.01 s)
🖖 "Once you have eliminated the impossible, whatever remains, however improbable, must be the truth." — Spock
error: invariant State::data_check is violated
  --> overlap.spock:95:8
   |
95 |     fn data_check(self) -> Bool {
   |        ^^^^^^^^^^
a shortest behavior to a state that violates it, 5 states:
  1  State::major
       cycle = Major
       survives = false
       call = CheckData
       key = Dead
       data = Rooted
       gc = LookKey
       client = TestKey
       result = Empty
  2  State::collect
       gc = DropKey
  3  State::collect
       key = Empty
       gc = LookData
  4  State::invoke
       client = Access
  5  State::invoke
       client = Returned
       result = Rooted
major_data_check: 124 distinct states, depth 5 (154 generated in 0.01 s)
🖖 "Highly illogical." — Spock
error: invariant State::data_write is violated
  --> overlap.spock:98:8
   |
98 |     fn data_write(self) -> Bool { !self.done() || self.call != SetData || self.result == Fresh }
   |        ^^^^^^^^^^
a shortest behavior to a state that violates it, 8 states:
  1  State::major
       cycle = Major
       survives = false
       call = SetData
       key = Dead
       data = Rooted
       gc = LookKey
       client = TestKey
       result = Empty
  2  State::collect
       gc = DropKey
  3  State::collect
       key = Empty
       gc = LookData
  4  State::collect
       gc = DropData
  5  State::invoke
       client = Access
  6  State::invoke
       data = Fresh
       client = Verify
  7  State::collect
       data = Empty
       gc = Swept
  8  State::invoke
       client = Returned
major_data_store: 210 distinct states, depth 8 (302 generated in 0.01 s)
🖖 "Fascinating. A most unexpected state." — Spock
error: invariant State::no_white_load is violated
   --> overlap.spock:100:8
    |
100 |     fn no_white_load(self) -> Bool { self.result != White }
    |        ^^^^^^^^^^^^^
a shortest behavior to a state that violates it, 5 states:
  1  State::white
       cycle = Major
       survives = false
       call = GetData
       key = Dead
       data = White
       gc = LookKey
       client = TestKey
       result = Empty
  2  State::collect
       gc = DropKey
  3  State::collect
       key = Empty
       gc = LookData
  4  State::invoke
       client = Access
  5  State::invoke
       client = Returned
       result = White
major_white: 15 distinct states, depth 5 (17 generated in 0.00 s)
🖖 "Highly illogical." — Spock
minor_keys: ok, 59 distinct states, depth 6 (65 generated in 0.01 s) 🖖
error: invariant State::data_read is violated
  --> overlap.spock:91:8
   |
91 |     fn data_read(self) -> Bool {
   |        ^^^^^^^^^
a shortest behavior to a state that violates it, 2 states:
  1  State::minor
       cycle = Minor
       survives = false
       call = GetData
       key = Locked
       data = Rooted
       gc = DropData
       client = Access
       result = Empty
  2  State::invoke
       client = Returned
       result = Rooted
minor_data_load: 16 distinct states, depth 2 (16 generated in 0.01 s)
🖖 "This design is highly illogical." — Spock
error: invariant State::data_check is violated
  --> overlap.spock:95:8
   |
95 |     fn data_check(self) -> Bool {
   |        ^^^^^^^^^^
a shortest behavior to a state that violates it, 2 states:
  1  State::minor
       cycle = Minor
       survives = false
       call = CheckData
       key = Locked
       data = Rooted
       gc = DropData
       client = Access
       result = Empty
  2  State::invoke
       client = Returned
       result = Rooted
minor_data_check: 24 distinct states, depth 2 (24 generated in 0.01 s)
🖖 "Once you have eliminated the impossible, whatever remains, however improbable, must be the truth." — Spock
error: invariant State::data_write is violated
  --> overlap.spock:98:8
   |
98 |     fn data_write(self) -> Bool { !self.done() || self.call != SetData || self.result == Fresh }
   |        ^^^^^^^^^^
a shortest behavior to a state that violates it, 5 states:
  1  State::minor
       cycle = Minor
       survives = false
       call = SetData
       key = Locked
       data = Rooted
       gc = DropData
       client = Access
       result = Empty
  2  State::invoke
       data = Fresh
       client = Verify
  3  State::collect
       data = Empty
       gc = Unlock
  4  State::collect
       key = Empty
       gc = Swept
  5  State::invoke
       client = Returned
minor_data_store: 58 distinct states, depth 5 (64 generated in 0.01 s)
🖖 "Highly illogical." — Spock
error: Recipe `raw` failed on line 14 with exit code 12
```
