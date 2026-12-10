import Cert.SubAction
import Cert.FairShape
/-! Written by `spockcert --lean`: a certificate and its program as Lean terms, checked by
the kernel (`decide +kernel`). The certificate is for refinement 0 of 1 (refines gate_spec::main via State::as_spec). -/
open SpockIR SpockCert
namespace Gate
def prog : Program :=
    { tys := #[SpockIR.Ty.bool, SpockIR.Ty.int, SpockIR.Ty.range 0 1, SpockIR.Ty.defn 0, SpockIR.Ty.map 2 3,
               SpockIR.Ty.defn 2, SpockIR.Ty.map 2 5, SpockIR.Ty.defn 1, SpockIR.Ty.defn 3],
      types := #[{ name := "Pc",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "Idle", fields := [] },
                              { name := "Waiting", fields := [] },
                              { name := "Crit", fields := [] },
                              { name := "Done", fields := [] }] },
                 { name := "State",
                   kind := SpockIR.TypeDefKind.struct [{ name := "pc", ty := 4 }, { name := "free", ty := 0 }] },
                 { name := "gate_spec::Pc",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "Idle", fields := [] },
                              { name := "Waiting", fields := [] },
                              { name := "Crit", fields := [] }] },
                 { name := "gate_spec::State", kind := SpockIR.TypeDefKind.struct [{ name := "pc", ty := 6 }] }],
      consts := #[{ name := "1", ty := 1, locals := [], value := some (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1) },
                  { name := "2", ty := 1, locals := [], value := some (SpockIR.Expr.mk (SpockIR.ExprKind.int 2) 1) }],
      fns := #[{ name := "State::as_spec",
                 params := 1,
                 locals := [{ name := "self", ty := 7 }, { name := "p", ty := 2 }],
                 ret := 8,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.struct
                             3
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.mapOf
                                  1
                                  (SpockIR.Domain.type 2)
                                  (SpockIR.Expr.mk
                                    (SpockIR.ExprKind.call
                                      1
                                      [SpockIR.Expr.mk
                                         (SpockIR.ExprKind.index
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7) 0)
                                             4)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                         3])
                                    5))
                                6])
                           8,
                 recursive := false },
               { name := "as_spec_pc",
                 params := 1,
                 locals := [{ name := "pc", ty := 3 }],
                 ret := 5,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.match_
                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3)
                             [(SpockIR.Pattern.ctor 0 0 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 5),
                              (SpockIR.Pattern.ctor 0 1 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 1 []) 5),
                              (SpockIR.Pattern.or [SpockIR.Pattern.ctor 0 2 [], SpockIR.Pattern.ctor 0 3 []],
                               SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 2 []) 5)])
                           5,
                 recursive := false },
               { name := "refines gate_spec::main via State::as_spec",
                 params := 2,
                 locals := [{ name := "self", ty := 7 },
                            { name := "next", ty := 7 },
                            { name := "mapped", ty := 8 },
                            { name := "mapped_next", ty := 8 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7])
                               8)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.let_
                                 3
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 7])
                                   8)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.or)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 8))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.enabled
                                         16
                                         [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8,
                                          SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 8])
                                       0))
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "refines gate_spec::main via State::as_spec (initial states)",
                 params := 1,
                 locals := [{ name := "self", ty := 7 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.enabled
                             17
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7])
                                8])
                           0,
                 recursive := false },
               { name := "refines gate_spec::main via State::as_spec (strongly_fair action 4, disabled)",
                 params := 2,
                 locals := [{ name := "self", ty := 7 }, { name := "arg", ty := 2 }, { name := "mapped", ty := 8 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7])
                               8)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.unary
                                 (SpockIR.UnOp.not)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.enabled
                                     18
                                     [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "refines gate_spec::main via State::as_spec (strongly_fair action 4, taken)",
                 params := 3,
                 locals := [{ name := "self", ty := 7 },
                            { name := "next", ty := 7 },
                            { name := "arg", ty := 2 },
                            { name := "mapped", ty := 8 },
                            { name := "mapped_next", ty := 8 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             3
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7])
                               8)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.let_
                                 4
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 7])
                                   8)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.enabled
                                     19
                                     [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 8,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 8])
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "refines gate_spec::main via State::as_spec (weakly_fair action 5, disabled)",
                 params := 2,
                 locals := [{ name := "self", ty := 7 }, { name := "arg", ty := 2 }, { name := "mapped", ty := 8 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7])
                               8)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.unary
                                 (SpockIR.UnOp.not)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.enabled
                                     20
                                     [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "refines gate_spec::main via State::as_spec (weakly_fair action 5, taken)",
                 params := 3,
                 locals := [{ name := "self", ty := 7 },
                            { name := "next", ty := 7 },
                            { name := "arg", ty := 2 },
                            { name := "mapped", ty := 8 },
                            { name := "mapped_next", ty := 8 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             3
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7])
                               8)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.let_
                                 4
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 7])
                                   8)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.enabled
                                     21
                                     [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 8,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 8])
                                   0))
                               0))
                           0,
                 recursive := false }],
      actions := #[{ name := "State::init",
                     params := 0,
                     locals := [{ name := "p", ty := 2 }],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct
                                   1
                                   [SpockIR.Expr.mk
                                      (SpockIR.ExprKind.mapOf
                                        0
                                        (SpockIR.Domain.type 2)
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 0 []) 3))
                                      4,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.bool true) 0])
                                 7) },
                   { name := "State::ask",
                     params := 2,
                     locals := [{ name := "self", ty := 7 }, { name := "p", ty := 2 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.eq)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.index
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7) 0)
                                         4)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                     3)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 0 []) 3))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.update
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7)
                                     [([SpockIR.PathStep.field 0,
                                        SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                       SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 1 []) 3)])
                                   7))
                               (SpockIR.Step.stop) },
                   { name := "State::take",
                     params := 2,
                     locals := [{ name := "self", ty := 7 }, { name := "p", ty := 2 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.eq)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.index
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7) 0)
                                         4)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                     3)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 1 []) 3))
                                 0)
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7) 1)
                                   0)
                                 (SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.struct
                                       1
                                       [SpockIR.Expr.mk
                                          (SpockIR.ExprKind.update
                                            (SpockIR.Expr.mk
                                              (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7) 0)
                                              4)
                                            [([SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                              SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 2 []) 3)])
                                          4,
                                        SpockIR.Expr.mk (SpockIR.ExprKind.bool false) 0])
                                     7))
                                 (SpockIR.Step.stop))
                               (SpockIR.Step.stop) },
                   { name := "State::finish",
                     params := 2,
                     locals := [{ name := "self", ty := 7 }, { name := "p", ty := 2 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.eq)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.index
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7) 0)
                                         4)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                     3)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 2 []) 3))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.update
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7)
                                     [([SpockIR.PathStep.field 0,
                                        SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                       SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 3 []) 3)])
                                   7))
                               (SpockIR.Step.stop) },
                   { name := "State::unlock",
                     params := 2,
                     locals := [{ name := "self", ty := 7 }, { name := "p", ty := 2 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.eq)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.index
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7) 0)
                                         4)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                     3)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 3 []) 3))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.struct
                                     1
                                     [SpockIR.Expr.mk
                                        (SpockIR.ExprKind.update
                                          (SpockIR.Expr.mk
                                            (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7) 0)
                                            4)
                                          [([SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                            SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 0 []) 3)])
                                        4,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.bool true) 0])
                                   7))
                               (SpockIR.Step.stop) },
                   { name := "State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 7 },
                                { name := "p", ty := 2 },
                                { name := "(step)", ty := 7 },
                                { name := "(step)", ty := 7 },
                                { name := "(step)", ty := 7 },
                                { name := "(step)", ty := 7 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.type 2)
                               (SpockIR.Step.any
                                 [SpockIR.Step.bind
                                    2
                                    1
                                    [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7,
                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                    (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 7)),
                                  SpockIR.Step.bind
                                    3
                                    2
                                    [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7,
                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                    (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 7)),
                                  SpockIR.Step.bind
                                    4
                                    3
                                    [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7,
                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                    (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 7)),
                                  SpockIR.Step.bind
                                    5
                                    4
                                    [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7,
                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                    (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 5) 7))]) },
                   { name := "gate_spec::State::init",
                     params := 0,
                     locals := [{ name := "p", ty := 2 }],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct
                                   3
                                   [SpockIR.Expr.mk
                                      (SpockIR.ExprKind.mapOf
                                        0
                                        (SpockIR.Domain.type 2)
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 5))
                                      6])
                                 8) },
                   { name := "gate_spec::State::request",
                     params := 2,
                     locals := [{ name := "self", ty := 8 }, { name := "p", ty := 2 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.eq)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.index
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8) 0)
                                         6)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                     5)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 5))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.struct
                                     3
                                     [SpockIR.Expr.mk
                                        (SpockIR.ExprKind.update
                                          (SpockIR.Expr.mk
                                            (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8) 0)
                                            6)
                                          [([SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                            SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 1 []) 5)])
                                        6])
                                   8))
                               (SpockIR.Step.stop) },
                   { name := "gate_spec::State::enter",
                     params := 2,
                     locals := [{ name := "self", ty := 8 }, { name := "p", ty := 2 }, { name := "q", ty := 2 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.eq)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.index
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8) 0)
                                         6)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                     5)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 1 []) 5))
                                 0)
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.quant
                                     false
                                     [(2, SpockIR.Domain.type 2)]
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.ne)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.index
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.field
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8)
                                                 0)
                                               6)
                                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2))
                                           5)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 2 []) 5))
                                       0))
                                   0)
                                 (SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.struct
                                       3
                                       [SpockIR.Expr.mk
                                          (SpockIR.ExprKind.update
                                            (SpockIR.Expr.mk
                                              (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8) 0)
                                              6)
                                            [([SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                              SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 2 []) 5)])
                                          6])
                                     8))
                                 (SpockIR.Step.stop))
                               (SpockIR.Step.stop) },
                   { name := "gate_spec::State::leave",
                     params := 2,
                     locals := [{ name := "self", ty := 8 }, { name := "p", ty := 2 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.eq)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.index
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8) 0)
                                         6)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                     5)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 2 []) 5))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.struct
                                     3
                                     [SpockIR.Expr.mk
                                        (SpockIR.ExprKind.update
                                          (SpockIR.Expr.mk
                                            (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8) 0)
                                            6)
                                          [([SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                            SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 5)])
                                        6])
                                   8))
                               (SpockIR.Step.stop) },
                   { name := "gate_spec::State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 8 },
                                { name := "p", ty := 2 },
                                { name := "(step)", ty := 8 },
                                { name := "(step)", ty := 8 },
                                { name := "(step)", ty := 8 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.type 2)
                               (SpockIR.Step.any
                                 [SpockIR.Step.bind
                                    2
                                    7
                                    [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8,
                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                    (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8)),
                                  SpockIR.Step.bind
                                    3
                                    8
                                    [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8,
                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                    (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 8)),
                                  SpockIR.Step.bind
                                    4
                                    9
                                    [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8,
                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                    (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 8))]) },
                   { name := "action 1",
                     params := 2,
                     locals := [{ name := "s", ty := 7 }, { name := "p", ty := 2 }, { name := "(step)", ty := 7 }],
                     body := SpockIR.Step.bind
                               2
                               2
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7,
                                SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                               (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 7)) },
                   { name := "action 2",
                     params := 2,
                     locals := [{ name := "s", ty := 7 }, { name := "p", ty := 2 }, { name := "(step)", ty := 7 }],
                     body := SpockIR.Step.bind
                               2
                               3
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7,
                                SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                               (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 7)) },
                   { name := "action 3",
                     params := 2,
                     locals := [{ name := "s", ty := 7 }, { name := "p", ty := 2 }, { name := "(step)", ty := 7 }],
                     body := SpockIR.Step.bind
                               2
                               4
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7,
                                SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                               (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 7)) },
                   { name := "action 4",
                     params := 2,
                     locals := [{ name := "s", ty := 8 }, { name := "p", ty := 2 }, { name := "(step)", ty := 8 }],
                     body := SpockIR.Step.bind
                               2
                               8
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8,
                                SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                               (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8)) },
                   { name := "action 5",
                     params := 2,
                     locals := [{ name := "s", ty := 8 }, { name := "p", ty := 2 }, { name := "(step)", ty := 8 }],
                     body := SpockIR.Step.bind
                               2
                               9
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8,
                                SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                               (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8)) },
                   { name := "gate_spec::State::next (to a state)",
                     params := 2,
                     locals := [{ name := "arg", ty := 8 }, { name := "target", ty := 8 }, { name := "step", ty := 8 }],
                     body := SpockIR.Step.bind
                               2
                               10
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8]
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 8))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8))
                                 (SpockIR.Step.stop)) },
                   { name := "gate_spec::State::init (to a state)",
                     params := 1,
                     locals := [{ name := "target", ty := 8 }, { name := "step", ty := 8 }],
                     body := SpockIR.Step.bind
                               1
                               6
                               []
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 8)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 8))
                                 (SpockIR.Step.stop)) },
                   { name := "action 4 (a change)",
                     params := 2,
                     locals := [{ name := "arg", ty := 8 }, { name := "arg", ty := 2 }, { name := "step", ty := 8 }],
                     body := SpockIR.Step.bind
                               2
                               14
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8,
                                SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.ne)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8))
                                 (SpockIR.Step.stop)) },
                   { name := "action 4 (to a state)",
                     params := 3,
                     locals := [{ name := "arg", ty := 8 },
                                { name := "arg", ty := 2 },
                                { name := "target", ty := 8 },
                                { name := "step", ty := 8 }],
                     body := SpockIR.Step.bind
                               3
                               14
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8,
                                SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.and)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 8)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.ne)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 8))
                                       0))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 8))
                                 (SpockIR.Step.stop)) },
                   { name := "action 5 (a change)",
                     params := 2,
                     locals := [{ name := "arg", ty := 8 }, { name := "arg", ty := 2 }, { name := "step", ty := 8 }],
                     body := SpockIR.Step.bind
                               2
                               15
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8,
                                SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.ne)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8))
                                 (SpockIR.Step.stop)) },
                   { name := "action 5 (to a state)",
                     params := 3,
                     locals := [{ name := "arg", ty := 8 },
                                { name := "arg", ty := 2 },
                                { name := "target", ty := 8 },
                                { name := "step", ty := 8 }],
                     body := SpockIR.Step.bind
                               3
                               15
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8,
                                SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.and)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 8)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.ne)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 8))
                                       0))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 8))
                                 (SpockIR.Step.stop)) }],
      state := 1,
      model := { name := "fair",
                 init := 0,
                 next := 5,
                 hidden := [],
                 log := none,
                 assumptions := [],
                 invariants := [],
                 inductive_ := [],
                 stepProperties := [2],
                 constraints := [],
                 stepConstraints := [],
                 properties := ((Lean.Json.parse "[{\"formula\":{\"State\":[3,[]]},\"locals\":[],\"name\":\"refines gate_spec::main via State::as_spec: initial states\",\"span\":{\"file\":0,\"hi\":2861,\"lo\":2827}},{\"formula\":{\"All\":[0,{\"Type\":2},{\"Or\":[{\"Eventually\":{\"Always\":{\"State\":[4,[{\"kind\":{\"Local\":0},\"span\":{\"file\":1,\"hi\":1229,\"lo\":1219},\"ty\":2}]]}}},{\"Always\":{\"Eventually\":{\"Step\":[5,[{\"kind\":{\"Local\":0},\"span\":{\"file\":1,\"hi\":1229,\"lo\":1219},\"ty\":2}]]}}}]}]},\"locals\":[{\"name\":\"p\",\"span\":{\"file\":1,\"hi\":1185,\"lo\":1184},\"ty\":2}],\"name\":\"refines gate_spec::main via State::as_spec: fairness 1\",\"span\":{\"file\":0,\"hi\":2861,\"lo\":2827}},{\"formula\":{\"All\":[0,{\"Type\":2},{\"Or\":[{\"Always\":{\"Eventually\":{\"State\":[6,[{\"kind\":{\"Local\":0},\"span\":{\"file\":1,\"hi\":1289,\"lo\":1279},\"ty\":2}]]}}},{\"Always\":{\"Eventually\":{\"Step\":[7,[{\"kind\":{\"Local\":0},\"span\":{\"file\":1,\"hi\":1289,\"lo\":1279},\"ty\":2}]]}}}]}]},\"locals\":[{\"name\":\"p\",\"span\":{\"file\":1,\"hi\":1247,\"lo\":1246},\"ty\":2}],\"name\":\"refines gate_spec::main via State::as_spec: fairness 2\",\"span\":{\"file\":0,\"hi\":2861,\"lo\":2827}}]").toOption.getD Lean.Json.null),
                 fairness := ((Lean.Json.parse "[{\"action\":11,\"args\":[{\"kind\":{\"Local\":0},\"span\":{\"file\":0,\"hi\":2678,\"lo\":2669},\"ty\":2}],\"binders\":[[0,{\"Type\":2}]],\"changes\":null,\"locals\":[{\"name\":\"p\",\"span\":{\"file\":0,\"hi\":2635,\"lo\":2634},\"ty\":2}],\"span\":{\"file\":0,\"hi\":2679,\"lo\":2644},\"strong\":true},{\"action\":12,\"args\":[{\"kind\":{\"Local\":0},\"span\":{\"file\":0,\"hi\":2739,\"lo\":2728},\"ty\":2}],\"binders\":[[0,{\"Type\":2}]],\"changes\":null,\"locals\":[{\"name\":\"p\",\"span\":{\"file\":0,\"hi\":2696,\"lo\":2695},\"ty\":2}],\"span\":{\"file\":0,\"hi\":2740,\"lo\":2705},\"strong\":false},{\"action\":13,\"args\":[{\"kind\":{\"Local\":0},\"span\":{\"file\":0,\"hi\":2800,\"lo\":2789},\"ty\":2}],\"binders\":[[0,{\"Type\":2}]],\"changes\":null,\"locals\":[{\"name\":\"p\",\"span\":{\"file\":0,\"hi\":2757,\"lo\":2756},\"ty\":2}],\"span\":{\"file\":0,\"hi\":2801,\"lo\":2766},\"strong\":false}]").toOption.getD Lean.Json.null),
                 symmetry := [],
                 view := none,
                 deadlock := true,
                 terminal := none,
                 fair := [{ action := 11,
                            args := [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 2],
                            binders := [(0, SpockIR.Domain.type 2)],
                            locals := 1,
                            strong := true,
                            changes := none },
                          { action := 12,
                            args := [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 2],
                            binders := [(0, SpockIR.Domain.type 2)],
                            locals := 1,
                            strong := false,
                            changes := none },
                          { action := 13,
                            args := [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 2],
                            binders := [(0, SpockIR.Domain.type 2)],
                            locals := 1,
                            strong := false,
                            changes := none }],
                 refinements := [{ map := 0,
                                   init := 6,
                                   next := 10,
                                   fairness := [{ action := 14,
                                                  args := [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 2],
                                                  binders := [(0, SpockIR.Domain.type 2)],
                                                  locals := 1,
                                                  strong := true,
                                                  changes := none },
                                                { action := 15,
                                                  args := [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 2],
                                                  binders := [(0, SpockIR.Domain.type 2)],
                                                  locals := 1,
                                                  strong := false,
                                                  changes := none }] }] } }
def k : Nat := 0
def file : File :=
    { st := #[SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.bool true],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.bool true],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.bool true],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.bool false],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.bool true],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.bool false],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.bool false],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.bool false],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.bool false],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 3 [])],
                 SpockIR.Val.bool false],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.bool false],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 3 [])],
                 SpockIR.Val.bool false]],
      rep := #[SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]]],
      ini := #[0],
      tgt := #[#[1, 2], #[3, 4], #[4, 5], #[6, 7], #[7, 8], #[8, 9], #[0, 10], #[10], #[11], #[11, 0], #[2], #[1]],
      seg := #[#[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])]]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])]],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])]]]]],
      wit := #[#[#[0, 0, 0, 0], #[0, 0, 0, 0]], #[#[0, 0, 0, 0], #[0, 0, 0, 0]], #[#[0, 0, 0, 0], #[0, 0, 0, 0]],
               #[#[0, 0, 0, 0], #[0, 0, 0, 0]], #[#[0, 0, 0, 0], #[0, 0, 0, 0]], #[#[0, 0, 0, 0], #[0, 0, 0, 0]],
               #[#[0, 0, 0, 0], #[0, 0, 0, 0]], #[#[0, 0, 0, 0]], #[#[0, 0, 0, 0]], #[#[0, 0, 0, 0], #[0, 0, 0, 0]],
               #[#[0, 0, 0, 0]], #[#[0, 0, 0, 0]]],
      q := #[#[false, true, false, false, true, false, false, false, false, false, false, false],
             #[false, false, true, false, true, false, false, false, false, false, false, false],
             #[false, false, false, true, false, false, true, true, false, false, true, false],
             #[false, false, false, false, false, true, false, false, true, true, false, true]],
      levels := #[#[[(1, none)], [(0, some 0)], [(1, none)], [(5, some 2)], [(0, some 0)], [(1, none)], [(3, some 4)],
                    [(4, some 2)], [(0, some 0), (1, some 3)], [(1, none)], [(2, some 4)], [(0, some 0), (0, some 5)]],
                  #[[(1, none)], [(1, none)], [(0, some 1)], [(1, none)], [(0, some 1)], [(5, some 3)], [(1, none)],
                    [(0, some 1), (1, some 2)], [(3, some 3)], [(4, some 5)], [(0, some 1), (0, some 4)],
                    [(2, some 5)]],
                  #[[], [], [], [(3, some 2)], [], [], [(1, some 4)], [(2, some 2)], [], [], [(0, some 4)], []],
                  #[[], [], [], [], [], [(3, some 3)], [], [], [(1, some 3)], [(2, some 5)], [], [(0, some 5)]]],
      depth := 2 }
theorem part_0 : certifySubPartIR prog k file 2 0 = true := by decide +kernel
theorem part_1 : certifySubPartIR prog k file 2 1 = true := by decide +kernel
theorem check : certifyIR prog k file = true :=
  certifyIR_of_subParts (n := 2) (by decide) fun j hj =>
    if h0 : j = 0 then h0 ▸ part_0 else
    if h1 : j = 1 then h1 ▸ part_1 else
    absurd hj (by omega)
/-- The refinement, over `Act.Run`, as a kernel-checked theorem. -/
theorem refines : type_of% (certifyIR_sound check) := certifyIR_sound check
/-- The fairness `refines` is about: the strengths (`true` = strong) of the spec's fairness
instances and of the model's helpers. Two empty lists make `refines` a safety theorem. -/
theorem fairness : fairShape prog k = some ([true, true, false, false], [true, true, false, false, false, false]) := by decide +kernel
end Gate
