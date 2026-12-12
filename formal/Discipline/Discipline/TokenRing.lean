import Discipline.Instance

/-!
# The discipline on the token ring, end to end

`accepted_discipline` instantiated on a real model: the token ring over the unordered network
(`spock/examples/effects/token_ring.spock`, model `bag`), its exported IR written out as a Lean
term below (`prog`, and the `op` marks beside it, `marks`). Every hypothesis is met, by the
kernel running the checks (`decide +kernel`) or by `Discipline.Instance`:

* the layout and the translation of `State::pass` succeed, and the checker accepts the term;
* the handler actions with a result (`send`, `recv`) yield pair literals (`OpsPair`);
* the state is the model's initial state (the first successor of `init` the evaluator lists),
  whose carrier holds the empty network `t₀`, and `pass(s₀, 0)` has no failing run;
* the driver runs the model's handler or gives up (a harness failure): it simulates the
  handler, its operations return, and its runs halt.

No hypothesis is left on `pass_discipline` but the prefix its statement is about. Since the
driver may give up, `pass_good_run` shows the statement is about something: the driver has a
good run of `pass(s₀, 0)` that performs an operation and ends in the successor the evaluator
lists. `pass_discipline_reach` is the same conclusion at every state the model
reaches and for every node, and `pass_good_reach` gives each successor there a good run;
`deliver_discipline_reach`, `deliver_good_reach` and `deliver_good_run` are the same for
`State::deliver`. "Every state the model reaches" is `Reachable`: any number of steps of `next`
from a state of `init`. The kernel lists the states within `K = 5` steps (`layers_ok`) and
checks that every state at step 6 is one of them (`layers_closed`), so they are all the states
there are (`Discipline.reach_upTo`). A driver other than `orGiveUp`, with its own state, and the
action `init` are in `Discipline.TokenRingSlot`.

`pass_discipline` is the conclusion: from every prefix of a driver run of `pass(s₀, 0)` the run
goes on to an end, and a good end replays its operations from `t₀` and is a successor of the IR
action. The program was written by `discipline`'s IR decoder from
`examples_effects_token_ring__bag.json` (as `ci/discipline.sh` exports it).
-/

namespace Discipline.TokenRingBag

open SpockIR Discipline Composed
open Composed.Source (SPrefix SVia)

def prog : Program :=
    { tys := #[SpockIR.Ty.bool, SpockIR.Ty.int, SpockIR.Ty.range 2 3, SpockIR.Ty.defn 0, SpockIR.Ty.tuple [2, 3],
               SpockIR.Ty.set 4, SpockIR.Ty.seq 4, SpockIR.Ty.map 2 0, SpockIR.Ty.defn 2, SpockIR.Ty.range 2 4,
               SpockIR.Ty.map 9 0, SpockIR.Ty.defn 1, SpockIR.Ty.tuple [8, 11], SpockIR.Ty.tuple [8, 4],
               SpockIR.Ty.defn 3, SpockIR.Ty.tuple [14, 11], SpockIR.Ty.tuple [14, 4], SpockIR.Ty.defn 4,
               SpockIR.Ty.tuple [17, 11], SpockIR.Ty.tuple [17, 4], SpockIR.Ty.defn 5, SpockIR.Ty.defn 6],
      types := #[{ name := "Msg", kind := SpockIR.TypeDefKind.variant [{ name := "Token", fields := [] }] },
                 { name := "Sent",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "Delivered", fields := [] }, { name := "Lost", fields := [] }] },
                 { name := "Bag", kind := SpockIR.TypeDefKind.struct [{ name := "flight", ty := 5 }] },
                 { name := "Fifo", kind := SpockIR.TypeDefKind.struct [{ name := "queue", ty := 6 }] },
                 { name := "Lossy", kind := SpockIR.TypeDefKind.struct [{ name := "flight", ty := 5 }] },
                 { name := "State",
                   kind := SpockIR.TypeDefKind.struct [{ name := "has", ty := 7 }, { name := "net", ty := 8 }] },
                 { name := "ring_spec::State",
                   kind := SpockIR.TypeDefKind.struct [{ name := "has", ty := 10 }] }],
      consts := #[{ name := "N",
                    ty := 1,
                    locals := [],
                    value := some (SpockIR.Expr.mk (SpockIR.ExprKind.int 3) 1) },
                  { name := "ring_spec::N",
                    ty := 1,
                    locals := [],
                    value := some (SpockIR.Expr.mk (SpockIR.ExprKind.const 0) 1) },
                  { name := "0",
                    ty := 1,
                    locals := [],
                    value := some (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1) },
                  { name := "N - 1",
                    ty := 1,
                    locals := [],
                    value := some (SpockIR.Expr.mk
                               (SpockIR.ExprKind.binary
                                 (SpockIR.BinOp.sub)
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.const 0) 1)
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                               1) },
                  { name := "N - 1",
                    ty := 1,
                    locals := [],
                    value := some (SpockIR.Expr.mk
                               (SpockIR.ExprKind.binary
                                 (SpockIR.BinOp.sub)
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.const 1) 1)
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                               1) }],
      fns := #[{ name := "State::holders",
                 params := 1,
                 locals := [{ name := "self", ty := 20 }, { name := "n", ty := 2 }],
                 ret := 1,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.sumOf
                             [(1, SpockIR.Domain.type 2)]
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.index
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20) 0)
                                       7)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                   0)
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1)
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1))
                               1))
                           1,
                 recursive := false },
               { name := "State::as_spec",
                 params := 1,
                 locals := [{ name := "self", ty := 20 }, { name := "n", ty := 2 }],
                 ret := 21,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.struct
                             6
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.mapOf
                                  1
                                  (SpockIR.Domain.type 2)
                                  (SpockIR.Expr.mk
                                    (SpockIR.ExprKind.index
                                      (SpockIR.Expr.mk
                                        (SpockIR.ExprKind.field
                                          (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20)
                                          0)
                                        7)
                                      (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                    0))
                                7])
                           21,
                 recursive := false },
               { name := "State::at_most_one",
                 params := 1,
                 locals := [{ name := "self", ty := 20 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.binary
                             (SpockIR.BinOp.le)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20])
                               1)
                             (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                           0,
                 recursive := false }],
      actions := #[{ name := "Bag::new",
                     params := 0,
                     locals := [],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct 2 [SpockIR.Expr.mk (SpockIR.ExprKind.set []) 5])
                                 8) },
                   { name := "Bag::send",
                     params := 3,
                     locals := [{ name := "self", ty := 8 }, { name := "to", ty := 2 }, { name := "m", ty := 3 }],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.tuple
                                   [SpockIR.Expr.mk
                                      (SpockIR.ExprKind.struct
                                        2
                                        [SpockIR.Expr.mk
                                           (SpockIR.ExprKind.binary
                                             (SpockIR.BinOp.union)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.field
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8)
                                                 0)
                                               5)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.set
                                                 [SpockIR.Expr.mk
                                                    (SpockIR.ExprKind.tuple
                                                      [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2,
                                                       SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 3])
                                                    4])
                                               5))
                                           5])
                                      8,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.ctor 1 0 []) 11])
                                 12) },
                   { name := "Bag::recv",
                     params := 1,
                     locals := [{ name := "self", ty := 8 }, { name := "p", ty := 4 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.set
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8) 0)
                                   5))
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.tuple
                                     [SpockIR.Expr.mk
                                        (SpockIR.ExprKind.struct
                                          2
                                          [SpockIR.Expr.mk
                                             (SpockIR.ExprKind.binary
                                               (SpockIR.BinOp.diff)
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.field
                                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8)
                                                   0)
                                                 5)
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.set
                                                   [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 4])
                                                 5))
                                             5])
                                        8,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 4])
                                   13)) },
                   { name := "Fifo::new",
                     params := 0,
                     locals := [],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct 3 [SpockIR.Expr.mk (SpockIR.ExprKind.seq []) 6])
                                 14) },
                   { name := "Fifo::send",
                     params := 3,
                     locals := [{ name := "self", ty := 14 },
                                { name := "to", ty := 2 },
                                { name := "m", ty := 3 }],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.tuple
                                   [SpockIR.Expr.mk
                                      (SpockIR.ExprKind.struct
                                        3
                                        [SpockIR.Expr.mk
                                           (SpockIR.ExprKind.builtin
                                             (SpockIR.Builtin.push)
                                             [SpockIR.Expr.mk
                                                (SpockIR.ExprKind.field
                                                  (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                                  0)
                                                6,
                                              SpockIR.Expr.mk
                                                (SpockIR.ExprKind.tuple
                                                  [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2,
                                                   SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 3])
                                                4])
                                           6])
                                      14,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.ctor 1 0 []) 11])
                                 15) },
                   { name := "Fifo::recv",
                     params := 1,
                     locals := [{ name := "self", ty := 14 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.gt)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.builtin
                                       (SpockIR.Builtin.len)
                                       [SpockIR.Expr.mk
                                          (SpockIR.ExprKind.field
                                            (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                            0)
                                          6])
                                     1)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.tuple
                                     [SpockIR.Expr.mk
                                        (SpockIR.ExprKind.struct
                                          3
                                          [SpockIR.Expr.mk
                                             (SpockIR.ExprKind.builtin
                                               (SpockIR.Builtin.tail)
                                               [SpockIR.Expr.mk
                                                  (SpockIR.ExprKind.field
                                                    (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                                    0)
                                                  6])
                                             6])
                                        14,
                                      SpockIR.Expr.mk
                                        (SpockIR.ExprKind.builtin
                                          (SpockIR.Builtin.head)
                                          [SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field
                                               (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                               0)
                                             6])
                                        4])
                                   16))
                               (SpockIR.Step.stop) },
                   { name := "Lossy::new",
                     params := 0,
                     locals := [],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct 4 [SpockIR.Expr.mk (SpockIR.ExprKind.set []) 5])
                                 17) },
                   { name := "Lossy::send",
                     params := 3,
                     locals := [{ name := "self", ty := 17 },
                                { name := "to", ty := 2 },
                                { name := "m", ty := 3 }],
                     body := SpockIR.Step.any
                               [SpockIR.Step.yield
                                  (SpockIR.Expr.mk
                                    (SpockIR.ExprKind.tuple
                                      [SpockIR.Expr.mk
                                         (SpockIR.ExprKind.struct
                                           4
                                           [SpockIR.Expr.mk
                                              (SpockIR.ExprKind.binary
                                                (SpockIR.BinOp.union)
                                                (SpockIR.Expr.mk
                                                  (SpockIR.ExprKind.field
                                                    (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 17)
                                                    0)
                                                  5)
                                                (SpockIR.Expr.mk
                                                  (SpockIR.ExprKind.set
                                                    [SpockIR.Expr.mk
                                                       (SpockIR.ExprKind.tuple
                                                         [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2,
                                                          SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 3])
                                                       4])
                                                  5))
                                              5])
                                         17,
                                       SpockIR.Expr.mk (SpockIR.ExprKind.ctor 1 0 []) 11])
                                    18),
                                SpockIR.Step.yield
                                  (SpockIR.Expr.mk
                                    (SpockIR.ExprKind.tuple
                                      [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 17,
                                       SpockIR.Expr.mk (SpockIR.ExprKind.ctor 1 1 []) 11])
                                    18)] },
                   { name := "Lossy::recv",
                     params := 1,
                     locals := [{ name := "self", ty := 17 }, { name := "p", ty := 4 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.set
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 17) 0)
                                   5))
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.tuple
                                     [SpockIR.Expr.mk
                                        (SpockIR.ExprKind.struct
                                          4
                                          [SpockIR.Expr.mk
                                             (SpockIR.ExprKind.binary
                                               (SpockIR.BinOp.diff)
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.field
                                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 17)
                                                   0)
                                                 5)
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.set
                                                   [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 4])
                                                 5))
                                             5])
                                        17,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 4])
                                   19)) },
                   { name := "State::init",
                     params := 0,
                     locals := [{ name := "net", ty := 8 }, { name := "n", ty := 2 }],
                     body := SpockIR.Step.bind
                               0
                               0
                               []
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.struct
                                     5
                                     [SpockIR.Expr.mk
                                        (SpockIR.ExprKind.mapOf
                                          1
                                          (SpockIR.Domain.type 2)
                                          (SpockIR.Expr.mk
                                            (SpockIR.ExprKind.binary
                                              (SpockIR.BinOp.eq)
                                              (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)
                                              (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1))
                                            0))
                                        7,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8])
                                   20)) },
                   { name := "State::pass",
                     params := 2,
                     locals := [{ name := "self", ty := 20 },
                                { name := "n", ty := 2 },
                                { name := "(step)", ty := 12 },
                                { name := "(tuple)", ty := 12 },
                                { name := "net", ty := 8 },
                                { name := "sent", ty := 11 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.index
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20) 0)
                                     7)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                 0)
                               (SpockIR.Step.bind
                                 2
                                 1
                                 [SpockIR.Expr.mk
                                    (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20) 1)
                                    8,
                                  SpockIR.Expr.mk
                                    (SpockIR.ExprKind.binary
                                      (SpockIR.BinOp.rem)
                                      (SpockIR.Expr.mk
                                        (SpockIR.ExprKind.binary
                                          (SpockIR.BinOp.add)
                                          (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)
                                          (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                                        1)
                                      (SpockIR.Expr.mk (SpockIR.ExprKind.const 0) 1))
                                    1,
                                  SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 0 []) 3]
                                 (SpockIR.Step.let_
                                   3
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 12)
                                   (SpockIR.Step.let_
                                     4
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.component
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 12)
                                         0)
                                       8)
                                     (SpockIR.Step.let_
                                       5
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.component
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 12)
                                           1)
                                         11)
                                       (SpockIR.Step.match_
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 5) 11)
                                         [(SpockIR.Pattern.ctor 1 0 [],
                                           SpockIR.Step.yield
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.update
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20)
                                                 [([SpockIR.PathStep.field 0,
                                                    SpockIR.PathStep.index
                                                      (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                                   SpockIR.Expr.mk (SpockIR.ExprKind.bool false) 0),
                                                  ([SpockIR.PathStep.field 1],
                                                   SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 8)])
                                               20)),
                                          (SpockIR.Pattern.ctor 1 1 [],
                                           SpockIR.Step.yield
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.update
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20)
                                                 [([SpockIR.PathStep.field 1],
                                                   SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 8)])
                                               20))])))))
                               (SpockIR.Step.stop) },
                   { name := "State::deliver",
                     params := 1,
                     locals := [{ name := "self", ty := 20 },
                                { name := "(step)", ty := 13 },
                                { name := "(tuple)", ty := 13 },
                                { name := "net", ty := 8 },
                                { name := "(tuple)", ty := 4 },
                                { name := "to", ty := 2 },
                                { name := "m", ty := 3 }],
                     body := SpockIR.Step.bind
                               1
                               2
                               [SpockIR.Expr.mk
                                  (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20) 1)
                                  8]
                               (SpockIR.Step.let_
                                 2
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 13)
                                 (SpockIR.Step.let_
                                   3
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.component
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 13)
                                       0)
                                     8)
                                   (SpockIR.Step.let_
                                     4
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.component
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 13)
                                         1)
                                       4)
                                     (SpockIR.Step.let_
                                       5
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.component
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 4)
                                           0)
                                         2)
                                       (SpockIR.Step.let_
                                         6
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.component
                                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 4)
                                             1)
                                           3)
                                         (SpockIR.Step.match_
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 6) 3)
                                           [(SpockIR.Pattern.ctor 0 0 [],
                                             SpockIR.Step.yield
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.update
                                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20)
                                                   [([SpockIR.PathStep.field 0,
                                                      SpockIR.PathStep.index
                                                        (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 5) 2)],
                                                     SpockIR.Expr.mk (SpockIR.ExprKind.bool true) 0),
                                                    ([SpockIR.PathStep.field 1],
                                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 8)])
                                                 20))])))))) },
                   { name := "State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 20 },
                                { name := "n", ty := 2 },
                                { name := "(step)", ty := 20 },
                                { name := "(step)", ty := 20 }],
                     body := SpockIR.Step.any
                               [SpockIR.Step.oneOf
                                  1
                                  (SpockIR.Domain.type 2)
                                  (SpockIR.Step.bind
                                    2
                                    10
                                    [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20,
                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                    (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 20))),
                                SpockIR.Step.bind
                                  3
                                  11
                                  [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20]
                                  (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 20))] },
                   { name := "ring_spec::State::init",
                     params := 0,
                     locals := [{ name := "n", ty := 9 }],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct
                                   6
                                   [SpockIR.Expr.mk
                                      (SpockIR.ExprKind.mapOf
                                        0
                                        (SpockIR.Domain.type 9)
                                        (SpockIR.Expr.mk
                                          (SpockIR.ExprKind.binary
                                            (SpockIR.BinOp.eq)
                                            (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                                            (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1))
                                          0))
                                      10])
                                 21) },
                   { name := "ring_spec::State::release",
                     params := 2,
                     locals := [{ name := "self", ty := 21 }, { name := "n", ty := 9 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.index
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21) 0)
                                     10)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 9))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.struct
                                     6
                                     [SpockIR.Expr.mk
                                        (SpockIR.ExprKind.update
                                          (SpockIR.Expr.mk
                                            (SpockIR.ExprKind.field
                                              (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21)
                                              0)
                                            10)
                                          [([SpockIR.PathStep.index
                                               (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 9)],
                                            SpockIR.Expr.mk (SpockIR.ExprKind.bool false) 0)])
                                        10])
                                   21))
                               (SpockIR.Step.stop) },
                   { name := "ring_spec::State::arrive",
                     params := 1,
                     locals := [{ name := "self", ty := 21 }, { name := "n", ty := 9 }, { name := "m", ty := 9 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.quant
                                   false
                                   [(1, SpockIR.Domain.type 9)]
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.unary
                                       (SpockIR.UnOp.not)
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.index
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field
                                               (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21)
                                               0)
                                             10)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 9))
                                         0))
                                     0))
                                 0)
                               (SpockIR.Step.oneOf
                                 2
                                 (SpockIR.Domain.type 9)
                                 (SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.struct
                                       6
                                       [SpockIR.Expr.mk
                                          (SpockIR.ExprKind.update
                                            (SpockIR.Expr.mk
                                              (SpockIR.ExprKind.field
                                                (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21)
                                                0)
                                              10)
                                            [([SpockIR.PathStep.index
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 9)],
                                              SpockIR.Expr.mk (SpockIR.ExprKind.bool true) 0)])
                                          10])
                                     21)))
                               (SpockIR.Step.stop) },
                   { name := "ring_spec::State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 21 },
                                { name := "n", ty := 9 },
                                { name := "(step)", ty := 21 },
                                { name := "(step)", ty := 21 }],
                     body := SpockIR.Step.any
                               [SpockIR.Step.oneOf
                                  1
                                  (SpockIR.Domain.type 9)
                                  (SpockIR.Step.bind
                                    2
                                    14
                                    [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21,
                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 9]
                                    (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 21))),
                                SpockIR.Step.bind
                                  3
                                  15
                                  [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21]
                                  (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 21))] }],
      state := 5,
      model := { name := "bag",
                 init := 9,
                 next := 12,
                 hidden := [],
                 log := none,
                 assumptions := [],
                 invariants := [2],
                 inductive_ := [],
                 stepProperties := [],
                 constraints := [],
                 stepConstraints := [],
                 properties := ((Lean.Json.parse "[]").toOption.getD Lean.Json.null),
                 fairness := ((Lean.Json.parse "[]").toOption.getD Lean.Json.null),
                 symmetry := [],
                 view := none,
                 deadlock := true,
                 terminal := none,
                 fair := [],
                 refinements := [] } }

def marks : Array (Option OpMark) :=
    #[some { iface := "Net", op := "new", res := false, resTy := none, ctor := true },
      some { iface := "Net", op := "send", res := true, resTy := some 11 },
      some { iface := "Net", op := "recv", res := true, resTy := some 4 }, none, none, none, none, none, none,
      none, none, none, none, none, none, none, none]


/-- The layout of the model (the decoder's, `Layout.of`). -/
def L : Layout := match Layout.of prog marks with
  | .ok L => L
  | .error _ => { prog, marks, handlers := [], cf := [0], inner := [], ctor := [0] }

/-- The evaluation context: the program and its constants. -/
def c : Ctx :=
  { prog := L.prog, consts := match Ctx.load prog with | .ok c => c.consts | .error _ => #[] }

/-- The evaluator's depth bound: the engine's and the certificates' (`SpockIR.maxDepth`). -/
def fuel : Nat := maxDepth

/-- `State::pass`. -/
def pass : ActionId := 10

/-- `State::init`. -/
def init : ActionId := 9

def T : Translated := match translate L pass with
  | .ok t => t
  | .error _ => { fr := 0, ℓ := 0, init := false, term := .ret 0 0, fns := [] }

/-- The initial state: the first successor of `init`. -/
def s₀ : Val := match runAction c fuel init [] with
  | .ok (s :: _) => s
  | _ => .bool false

/-- Its carrier, the network. -/
def t₀ : Val := (carrierL L.cf s₀).getD (.bool false)

def args : List Val := [.int 0]

theorem layout_ok : (Layout.of prog marks).isOk = true := by decide +kernel
theorem consts_ok : (Ctx.load prog).isOk = true := by decide +kernel
theorem pass_name : (L.prog.actions[pass]?.map (·.name)) = some "State::pass" := by decide +kernel
theorem init_name : (L.prog.actions[init]?.map (·.name)) = some "State::init" := by decide +kernel

theorem translate_ok : translate L pass = .ok T := by
  have h : (translate L pass).isOk = true := by decide +kernel
  unfold T
  revert h
  cases translate L pass <;> simp [Except.isOk, Except.toBool]

theorem T_init : T.init = false := by decide +kernel
theorem T_accepted : disciplineB [T.fr] T.ℓ T.term = true := by decide +kernel
theorem ops_pair : opsPairB L = true := by decide +kernel

theorem carrier_s₀ : carrierL L.cf s₀ = some t₀ := by
  have h : (carrierL L.cf s₀).isSome = true := by decide +kernel
  unfold t₀
  revert h
  cases carrierL L.cf s₀ <;> simp

theorem pass_called : wellCalledB L.prog pass (args.length + 1) = true := by decide +kernel

theorem pass_runs : (runAction c fuel pass (s₀ :: args)).isOk = true := by decide +kernel

/-- **The discipline on `pass(s₀, 0)` of the token ring over a bag.** -/
theorem pass_discipline {log : List (Event OpE)} {w : Unit × Val}
    (hpre : SPrefix (orGiveUp (hd (L.den c fuel))) (fun v => v) (T.term.toTm (L.den c fuel))
      (env0 T (frame0 L pass s₀ args) t₀) () log w) :
    ∃ log' o, SVia (orGiveUp (hd (L.den c fuel))) (fun v => v) (T.term.toTm (L.den c fuel))
        (env0 T (frame0 L pass s₀ args) t₀) () log w log' o ∧
      ∀ d t', o = .ok (d, t') () → Prog.Replay (orGiveUp (hd (L.den c fuel))) (log ++ log') t₀ t' ∧
        (actionProg c fuel pass (s₀ :: args)).Run default (.ok () (plugL L.cf d t')) :=
  accepted_discipline_checked rfl translate_ok T_init T_accepted ops_pair carrier_s₀ pass_called
    pass_runs hpre

/-! ## The statement is about a run -/

/-- The first successor of `pass(s₀, 0)` the evaluator lists. -/
def s₁ : Val := match succs c fuel pass (s₀ :: args) with
  | s :: _ => s
  | [] => .bool false

theorem s₁_mem : s₁ ∈ succs c fuel pass (s₀ :: args) := by
  have h : (succs c fuel pass (s₀ :: args)).isEmpty = false := by decide +kernel
  unfold s₁
  revert h
  cases succs c fuel pass (s₀ :: args) <;> simp

/-- The network of `s₁` is not the empty network `t₀`: the token is in flight. -/
theorem s₁_moved : (match carrierL L.cf s₁ with
    | some t => Val.cmp t t₀ != .eq
    | none => false) = true := by decide +kernel

/-- **The driver has a good run of `pass(s₀, 0)`**: it performs at least one operation, ends
in the successor `s₁` of the IR action, and its handle is `t₀` after its log. -/
theorem pass_good_run : ∃ log d t',
    Composed.Source.SEval (orGiveUp (hd (L.den c fuel))) (fun v => v) (T.term.toTm (L.den c fuel))
      (env0 T (frame0 L pass s₀ args) t₀) () log (.ok (d, t') ()) ∧
    s₁ = plugL L.cf d t' ∧ Prog.Replay (orGiveUp (hd (L.den c fuel))) log t₀ t' ∧ log ≠ [] :=
  accepted_good_run_moved rfl translate_ok T_init T_accepted ops_pair carrier_s₀ pass_called
    pass_runs s₁_mem s₁_moved

/-! ## `deliver` -/

/-- `State::deliver`. -/
def deliver : ActionId := 11

def Td : Translated := match translate L deliver with
  | .ok t => t
  | .error _ => { fr := 0, ℓ := 0, init := false, term := .ret 0 0, fns := [] }

theorem deliver_name : (L.prog.actions[deliver]?.map (·.name)) = some "State::deliver" := by
  decide +kernel

theorem translateD_ok : translate L deliver = .ok Td := by
  have h : (translate L deliver).isOk = true := by decide +kernel
  unfold Td
  revert h
  cases translate L deliver <;> simp [Except.isOk, Except.toBool]

theorem Td_init : Td.init = false := by decide +kernel
theorem Td_accepted : disciplineB [Td.fr] Td.ℓ Td.term = true := by decide +kernel
theorem deliver_called : wellCalledB L.prog deliver (([] : List Val).length + 1) = true := by
  decide +kernel

/-- The network of `s₁`: the token in flight. -/
def t₁ : Val := (carrierL L.cf s₁).getD (.bool false)

theorem carrier_s₁ : carrierL L.cf s₁ = some t₁ := by
  have h : (carrierL L.cf s₁).isSome = true := by decide +kernel
  unfold t₁
  revert h
  cases carrierL L.cf s₁ <;> simp

theorem deliver_runs : (runAction c fuel deliver [s₁]).isOk = true := by decide +kernel

/-- The first successor of `deliver(s₁)` the evaluator lists. -/
def s₂ : Val := match succs c fuel deliver [s₁] with
  | s :: _ => s
  | [] => .bool false

theorem s₂_mem : s₂ ∈ succs c fuel deliver [s₁] := by
  have h : (succs c fuel deliver [s₁]).isEmpty = false := by decide +kernel
  unfold s₂
  revert h
  cases succs c fuel deliver [s₁] <;> simp

/-- The network of `s₂` is not that of `s₁`: the token was taken. -/
theorem s₂_moved : (match carrierL L.cf s₂ with
    | some t => Val.cmp t t₁ != .eq
    | none => false) = true := by decide +kernel

/-- **The driver has a good run of `deliver(s₁)`**, the state after `pass(s₀, 0)`: it performs
at least one operation and ends in the successor `s₂` of the IR action. -/
theorem deliver_good_run : ∃ log d t',
    Composed.Source.SEval (orGiveUp (hd (L.den c fuel))) (fun v => v)
      (Td.term.toTm (L.den c fuel)) (env0 Td (frame0 L deliver s₁ []) t₁) () log
      (.ok (d, t') ()) ∧
    s₂ = plugL L.cf d t' ∧ Prog.Replay (orGiveUp (hd (L.den c fuel))) log t₁ t' ∧ log ≠ [] :=
  accepted_good_run_moved rfl translateD_ok Td_init Td_accepted ops_pair carrier_s₁
    deliver_called deliver_runs s₂_mem s₂_moved

/-! ## Every state the model reaches, every node -/

/-- The layers are closed at this step: the ring of three is back in its initial state after a
`pass` and a `deliver` per node. -/
def K : Nat := 5

/-- `pass(s, i)`'s arguments. -/
def argsAt (i : Nat) : List Val := [.int i]

theorem layers_ok : layersOkB c fuel (K + 1) = true := by decide +kernel

/-- **The layers are closed**: every state at step 6 is, as a term, a state within 5 steps. -/
theorem layers_closed : closedB c fuel K = true := by decide +kernel

/-- At every state the evaluator lists within `K` steps: the state has a carrier, and the
evaluator lists the successors of `pass` at every node and of `deliver` without error. -/
theorem checks : ((upTo c fuel K).all fun s =>
    (carrierL L.cf s).isSome &&
      ((List.range 3).all fun i => (runAction c fuel pass (s :: argsAt i)).isOk) &&
      (runAction c fuel deliver [s]).isOk) = true := by
  decide +kernel

/-- The model has a state at each step up to `K`, and six states in all within `K` steps. -/
theorem layers_inhabited :
    ((List.range (K + 1)).all fun k => !(layer c fuel k).isEmpty) = true := by decide +kernel

/-- The states within `K` steps are six different states: no two of the listed ones are equal
in Spock's order. -/
theorem states_distinct : ((upTo c fuel K).length == 6 &&
    (List.range 6).all fun i => (List.range 6).all fun j =>
      i == j || ((upTo c fuel K)[i]?.bind fun a => (upTo c fuel K)[j]?.map fun b =>
        Val.cmp a b != .eq) == some true) = true := by
  decide +kernel

/-- The model reaches `s`, in some number of steps of `next` from a state of `init`. -/
def Reachable (s : Val) : Prop := ∃ k, ReachIn c fuel k s

/-- **The checks hold at every state the model reaches.** -/
theorem checks_at {s : Val} (hr : Reachable s) : (carrierL L.cf s).isSome = true ∧
    (∀ i, i < 3 → (runAction c fuel pass (s :: argsAt i)).isOk = true) ∧
    (runAction c fuel deliver [s]).isOk = true := by
  obtain ⟨k, hr⟩ := hr
  have h := checks
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have := h s (reach_upTo layers_ok layers_closed hr)
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- A state the model reaches has a carrier: the hypothesis `ht` below is met. -/
theorem carrier_reach {s : Val} (hr : Reachable s) : ∃ t, carrierL L.cf s = some t :=
  Option.isSome_iff_exists.1 (checks_at hr).1

/-- **The discipline on `pass(s, i)` at every state `s` the model reaches and every node
`i`.** -/
theorem pass_discipline_reach {s : Val} (hr : Reachable s) {i : Nat} (hi : i < 3) {t : Val}
    (ht : carrierL L.cf s = some t) {log : List (Event OpE)} {w : Unit × Val}
    (hpre : SPrefix (orGiveUp (hd (L.den c fuel))) (fun v => v) (T.term.toTm (L.den c fuel))
      (env0 T (frame0 L pass s (argsAt i)) t) () log w) :
    ∃ log' o, SVia (orGiveUp (hd (L.den c fuel))) (fun v => v) (T.term.toTm (L.den c fuel))
        (env0 T (frame0 L pass s (argsAt i)) t) () log w log' o ∧
      ∀ d t', o = .ok (d, t') () → Prog.Replay (orGiveUp (hd (L.den c fuel))) (log ++ log') t t' ∧
        (actionProg c fuel pass (s :: argsAt i)).Run default (.ok () (plugL L.cf d t')) :=
  accepted_discipline_checked (args := argsAt i) rfl translate_ok T_init T_accepted ops_pair ht
    pass_called ((checks_at hr).2.1 i hi) hpre

/-- **Each successor of `pass(s, i)` there is the end of a good run of the driver.** -/
theorem pass_good_reach {s : Val} (hr : Reachable s) {i : Nat} (hi : i < 3) {t : Val}
    (ht : carrierL L.cf s = some t) {s' : Val}
    (hs' : (actionProg c fuel pass (s :: argsAt i)).Run default (.ok () s')) :
    ∃ log d t', Composed.Source.SEval (orGiveUp (hd (L.den c fuel))) (fun v => v)
        (T.term.toTm (L.den c fuel)) (env0 T (frame0 L pass s (argsAt i)) t) () log
        (.ok (d, t') ()) ∧
      s' = plugL L.cf d t' ∧ Prog.Replay (orGiveUp (hd (L.den c fuel))) log t t' :=
  accepted_good_run (args := argsAt i) rfl translate_ok T_init T_accepted ops_pair ht pass_called
    ((checks_at hr).2.1 i hi) (mem_succs ((checks_at hr).2.1 i hi) hs')

/-- **The discipline on `deliver(s)` at every state `s` the model reaches.** -/
theorem deliver_discipline_reach {s : Val} (hr : Reachable s) {t : Val}
    (ht : carrierL L.cf s = some t) {log : List (Event OpE)} {w : Unit × Val}
    (hpre : SPrefix (orGiveUp (hd (L.den c fuel))) (fun v => v) (Td.term.toTm (L.den c fuel))
      (env0 Td (frame0 L deliver s []) t) () log w) :
    ∃ log' o, SVia (orGiveUp (hd (L.den c fuel))) (fun v => v) (Td.term.toTm (L.den c fuel))
        (env0 Td (frame0 L deliver s []) t) () log w log' o ∧
      ∀ d t', o = .ok (d, t') () → Prog.Replay (orGiveUp (hd (L.den c fuel))) (log ++ log') t t' ∧
        (actionProg c fuel deliver [s]).Run default (.ok () (plugL L.cf d t')) :=
  accepted_discipline_checked (args := []) rfl translateD_ok Td_init Td_accepted ops_pair ht
    deliver_called (checks_at hr).2.2 hpre

/-- **Each successor of `deliver(s)` there is the end of a good run of the driver.** -/
theorem deliver_good_reach {s : Val} (hr : Reachable s) {t : Val}
    (ht : carrierL L.cf s = some t) {s' : Val}
    (hs' : (actionProg c fuel deliver [s]).Run default (.ok () s')) :
    ∃ log d t', Composed.Source.SEval (orGiveUp (hd (L.den c fuel))) (fun v => v)
        (Td.term.toTm (L.den c fuel)) (env0 Td (frame0 L deliver s []) t) () log
        (.ok (d, t') ()) ∧
      s' = plugL L.cf d t' ∧ Prog.Replay (orGiveUp (hd (L.den c fuel))) log t t' :=
  accepted_good_run (args := []) rfl translateD_ok Td_init Td_accepted ops_pair ht deliver_called
    (checks_at hr).2.2 (mem_succs (checks_at hr).2.2 hs')

end Discipline.TokenRingBag
