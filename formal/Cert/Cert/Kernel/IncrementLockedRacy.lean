import Cert.SubAction
import Cert.FairShape
/-! Written by `spockcert --lean`: a certificate and its program as Lean terms, checked by
the kernel (`decide +kernel`). The certificate is for refinement 1 of 2 (refines increment_racy::main via State::as_racy). -/
open SpockIR SpockCert
namespace IncrementLockedRacy
def prog : Program :=
    { tys := #[SpockIR.Ty.bool, SpockIR.Ty.int, SpockIR.Ty.range 0 1, SpockIR.Ty.defn 0, SpockIR.Ty.map 2 3,
               SpockIR.Ty.map 2 1, SpockIR.Ty.defn 6, SpockIR.Ty.defn 2, SpockIR.Ty.map 2 7, SpockIR.Ty.defn 4,
               SpockIR.Ty.map 2 9, SpockIR.Ty.defn 1, SpockIR.Ty.defn 3, SpockIR.Ty.defn 5],
      types := #[{ name := "Pc",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "Start", fields := [] },
                              { name := "Inc", fields := [] },
                              { name := "Done", fields := [] }] },
                 { name := "State",
                   kind := SpockIR.TypeDefKind.struct
                             [{ name := "pc", ty := 4 },
                              { name := "counter", ty := 1 },
                              { name := "tmp", ty := 5 },
                              { name := "lock", ty := 6 }] },
                 { name := "increment_abstract::Pc",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "Start", fields := [] }, { name := "Done", fields := [] }] },
                 { name := "increment_abstract::State",
                   kind := SpockIR.TypeDefKind.struct [{ name := "pc", ty := 8 }, { name := "counter", ty := 1 }] },
                 { name := "increment_racy::Pc",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "Start", fields := [] },
                              { name := "Inc", fields := [] },
                              { name := "Done", fields := [] }] },
                 { name := "increment_racy::State",
                   kind := SpockIR.TypeDefKind.struct
                             [{ name := "pc", ty := 10 }, { name := "counter", ty := 1 }, { name := "tmp", ty := 5 }] },
                 { name := "Option<1..=2>",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "None", fields := [] },
                              { name := "Some", fields := [{ name := "0", ty := 2 }] }] }],
      consts := #[{ name := "1", ty := 1, locals := [], value := some (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1) },
                  { name := "2", ty := 1, locals := [], value := some (SpockIR.Expr.mk (SpockIR.ExprKind.int 2) 1) }],
      fns := #[{ name := "State::as_abstract",
                 params := 1,
                 locals := [{ name := "self", ty := 11 }, { name := "t", ty := 2 }],
                 ret := 12,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.struct
                             3
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.mapOf
                                  1
                                  (SpockIR.Domain.type 2)
                                  (SpockIR.Expr.mk
                                    (SpockIR.ExprKind.call
                                      2
                                      [SpockIR.Expr.mk
                                         (SpockIR.ExprKind.index
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11) 0)
                                             4)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                         3])
                                    7))
                                8,
                              SpockIR.Expr.mk
                                (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11) 1)
                                1])
                           12,
                 recursive := false },
               { name := "State::as_racy",
                 params := 1,
                 locals := [{ name := "self", ty := 11 }, { name := "t", ty := 2 }],
                 ret := 13,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.struct
                             5
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.mapOf
                                  1
                                  (SpockIR.Domain.type 2)
                                  (SpockIR.Expr.mk
                                    (SpockIR.ExprKind.call
                                      3
                                      [SpockIR.Expr.mk
                                         (SpockIR.ExprKind.index
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11) 0)
                                             4)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                         3])
                                    9))
                                10,
                              SpockIR.Expr.mk
                                (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11) 1)
                                1,
                              SpockIR.Expr.mk
                                (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11) 2)
                                5])
                           13,
                 recursive := false },
               { name := "as_abstract_pc",
                 params := 1,
                 locals := [{ name := "pc", ty := 3 }],
                 ret := 7,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.match_
                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3)
                             [(SpockIR.Pattern.or [SpockIR.Pattern.ctor 0 0 [], SpockIR.Pattern.ctor 0 1 []],
                               SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 7),
                              (SpockIR.Pattern.ctor 0 2 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 1 []) 7)])
                           7,
                 recursive := false },
               { name := "as_racy_pc",
                 params := 1,
                 locals := [{ name := "pc", ty := 3 }],
                 ret := 9,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.match_
                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3)
                             [(SpockIR.Pattern.ctor 0 0 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 0 []) 9),
                              (SpockIR.Pattern.ctor 0 1 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 1 []) 9),
                              (SpockIR.Pattern.ctor 0 2 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 2 []) 9)])
                           9,
                 recursive := false },
               { name := "increment_racy::State::as_abstract",
                 params := 1,
                 locals := [{ name := "self", ty := 13 }, { name := "t", ty := 2 }],
                 ret := 12,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.struct
                             3
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.mapOf
                                  1
                                  (SpockIR.Domain.type 2)
                                  (SpockIR.Expr.mk
                                    (SpockIR.ExprKind.call
                                      5
                                      [SpockIR.Expr.mk
                                         (SpockIR.ExprKind.index
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13) 0)
                                             10)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                         9])
                                    7))
                                8,
                              SpockIR.Expr.mk
                                (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13) 1)
                                1])
                           12,
                 recursive := false },
               { name := "increment_racy::as_abstract_pc",
                 params := 1,
                 locals := [{ name := "pc", ty := 9 }],
                 ret := 7,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.match_
                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                             [(SpockIR.Pattern.or [SpockIR.Pattern.ctor 4 0 [], SpockIR.Pattern.ctor 4 1 []],
                               SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 7),
                              (SpockIR.Pattern.ctor 4 2 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 1 []) 7)])
                           7,
                 recursive := false },
               { name := "refines increment_abstract::main via State::as_abstract",
                 params := 2,
                 locals := [{ name := "self", ty := 11 },
                            { name := "next", ty := 11 },
                            { name := "mapped", ty := 12 },
                            { name := "mapped_next", ty := 12 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11])
                               12)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.let_
                                 3
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 11])
                                   12)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.or)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 12)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 12))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.enabled
                                         10
                                         [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 12,
                                          SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 12])
                                       0))
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "refines increment_abstract::main via State::as_abstract (initial states)",
                 params := 1,
                 locals := [{ name := "self", ty := 11 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.enabled
                             11
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11])
                                12])
                           0,
                 recursive := false },
               { name := "refines increment_racy::main via State::as_racy",
                 params := 2,
                 locals := [{ name := "self", ty := 11 },
                            { name := "next", ty := 11 },
                            { name := "mapped", ty := 13 },
                            { name := "mapped_next", ty := 13 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 1 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11])
                               13)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.let_
                                 3
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call 1 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 11])
                                   13)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.or)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 13)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 13))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.enabled
                                         12
                                         [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 13,
                                          SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 13])
                                       0))
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "refines increment_racy::main via State::as_racy (initial states)",
                 params := 1,
                 locals := [{ name := "self", ty := 11 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.enabled
                             13
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.call 1 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11])
                                13])
                           0,
                 recursive := false }],
      actions := #[{ name := "State::init",
                     params := 0,
                     locals := [{ name := "t", ty := 2 }, { name := "t", ty := 2 }],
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
                                    SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1,
                                    SpockIR.Expr.mk
                                      (SpockIR.ExprKind.mapOf
                                        1
                                        (SpockIR.Domain.type 2)
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1))
                                      5,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 0 []) 6])
                                 11) },
                   { name := "State::get_counter",
                     params := 2,
                     locals := [{ name := "self", ty := 11 }, { name := "t", ty := 2 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.and)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.binary
                                       (SpockIR.BinOp.eq)
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.index
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11) 0)
                                             4)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                         3)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 0 []) 3))
                                     0)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.binary
                                       (SpockIR.BinOp.eq)
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11) 3)
                                         6)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 0 []) 6))
                                     0))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.update
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11)
                                     [([SpockIR.PathStep.field 0,
                                        SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                       SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 1 []) 3),
                                      ([SpockIR.PathStep.field 2,
                                        SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                       SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11) 1)
                                         1),
                                      ([SpockIR.PathStep.field 3],
                                       SpockIR.Expr.mk
                                         (SpockIR.ExprKind.ctor 6 1 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                         6)])
                                   11))
                               (SpockIR.Step.stop) },
                   { name := "State::inc_counter",
                     params := 2,
                     locals := [{ name := "self", ty := 11 }, { name := "t", ty := 2 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.and)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.binary
                                       (SpockIR.BinOp.eq)
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.index
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11) 0)
                                             4)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                         3)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 1 []) 3))
                                     0)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.binary
                                       (SpockIR.BinOp.eq)
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11) 3)
                                         6)
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.ctor 6 1 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                         6))
                                     0))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.update
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11)
                                     [([SpockIR.PathStep.field 0,
                                        SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                       SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 2 []) 3),
                                      ([SpockIR.PathStep.field 1],
                                       SpockIR.Expr.mk
                                         (SpockIR.ExprKind.binary
                                           (SpockIR.BinOp.add)
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.index
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.field
                                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11)
                                                   2)
                                                 5)
                                               (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                             1)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                                         1),
                                      ([SpockIR.PathStep.field 3], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 0 []) 6)])
                                   11))
                               (SpockIR.Step.stop) },
                   { name := "State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 11 },
                                { name := "t", ty := 2 },
                                { name := "(step)", ty := 11 },
                                { name := "(step)", ty := 11 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.type 2)
                               (SpockIR.Step.any
                                 [SpockIR.Step.bind
                                    2
                                    1
                                    [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11,
                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                    (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 11)),
                                  SpockIR.Step.bind
                                    3
                                    2
                                    [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11,
                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                    (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 11))]) },
                   { name := "increment_abstract::State::init",
                     params := 0,
                     locals := [{ name := "t", ty := 2 }],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct
                                   3
                                   [SpockIR.Expr.mk
                                      (SpockIR.ExprKind.mapOf
                                        0
                                        (SpockIR.Domain.type 2)
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 7))
                                      8,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1])
                                 12) },
                   { name := "increment_abstract::State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 12 }, { name := "t", ty := 2 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.type 2)
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.index
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12) 0)
                                           8)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                       7)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 7))
                                   0)
                                 (SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12)
                                       [([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 1 []) 7),
                                        ([SpockIR.PathStep.field 1],
                                         SpockIR.Expr.mk
                                           (SpockIR.ExprKind.binary
                                             (SpockIR.BinOp.add)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.field
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12)
                                                 1)
                                               1)
                                             (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                                           1)])
                                     12))
                                 (SpockIR.Step.stop)) },
                   { name := "increment_racy::State::init",
                     params := 0,
                     locals := [{ name := "t", ty := 2 }, { name := "t", ty := 2 }],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct
                                   5
                                   [SpockIR.Expr.mk
                                      (SpockIR.ExprKind.mapOf
                                        0
                                        (SpockIR.Domain.type 2)
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 0 []) 9))
                                      10,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1,
                                    SpockIR.Expr.mk
                                      (SpockIR.ExprKind.mapOf
                                        1
                                        (SpockIR.Domain.type 2)
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1))
                                      5])
                                 13) },
                   { name := "increment_racy::State::get_counter",
                     params := 2,
                     locals := [{ name := "self", ty := 13 }, { name := "t", ty := 2 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.eq)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.index
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13) 0)
                                         10)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                     9)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 0 []) 9))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.update
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13)
                                     [([SpockIR.PathStep.field 0,
                                        SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                       SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 1 []) 9),
                                      ([SpockIR.PathStep.field 2,
                                        SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                       SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13) 1)
                                         1)])
                                   13))
                               (SpockIR.Step.stop) },
                   { name := "increment_racy::State::inc_counter",
                     params := 2,
                     locals := [{ name := "self", ty := 13 }, { name := "t", ty := 2 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.eq)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.index
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13) 0)
                                         10)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                     9)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 1 []) 9))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.update
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13)
                                     [([SpockIR.PathStep.field 0,
                                        SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                       SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 2 []) 9),
                                      ([SpockIR.PathStep.field 1],
                                       SpockIR.Expr.mk
                                         (SpockIR.ExprKind.binary
                                           (SpockIR.BinOp.add)
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.index
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.field
                                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13)
                                                   2)
                                                 5)
                                               (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                             1)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                                         1)])
                                   13))
                               (SpockIR.Step.stop) },
                   { name := "increment_racy::State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 13 },
                                { name := "t", ty := 2 },
                                { name := "(step)", ty := 13 },
                                { name := "(step)", ty := 13 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.type 2)
                               (SpockIR.Step.any
                                 [SpockIR.Step.bind
                                    2
                                    7
                                    [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13,
                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                    (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 13)),
                                  SpockIR.Step.bind
                                    3
                                    8
                                    [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13,
                                     SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                    (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 13))]) },
                   { name := "increment_abstract::State::next (to a state)",
                     params := 2,
                     locals := [{ name := "arg", ty := 12 },
                                { name := "target", ty := 12 },
                                { name := "step", ty := 12 }],
                     body := SpockIR.Step.bind
                               2
                               5
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12]
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 12)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 12))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 12))
                                 (SpockIR.Step.stop)) },
                   { name := "increment_abstract::State::init (to a state)",
                     params := 1,
                     locals := [{ name := "target", ty := 12 }, { name := "step", ty := 12 }],
                     body := SpockIR.Step.bind
                               1
                               4
                               []
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 12)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 12))
                                 (SpockIR.Step.stop)) },
                   { name := "increment_racy::State::next (to a state)",
                     params := 2,
                     locals := [{ name := "arg", ty := 13 },
                                { name := "target", ty := 13 },
                                { name := "step", ty := 13 }],
                     body := SpockIR.Step.bind
                               2
                               9
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13]
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 13)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 13))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 13))
                                 (SpockIR.Step.stop)) },
                   { name := "increment_racy::State::init (to a state)",
                     params := 1,
                     locals := [{ name := "target", ty := 13 }, { name := "step", ty := 13 }],
                     body := SpockIR.Step.bind
                               1
                               6
                               []
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 13)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 13))
                                 (SpockIR.Step.stop)) }],
      state := 1,
      model := { name := "two_threads",
                 init := 0,
                 next := 3,
                 hidden := [],
                 log := none,
                 assumptions := [],
                 invariants := [],
                 inductive_ := [],
                 stepProperties := [6, 8],
                 constraints := [],
                 stepConstraints := [],
                 properties := ((Lean.Json.parse "[{\"formula\":{\"State\":[7,[]]},\"locals\":[],\"name\":\"refines increment_abstract::main via State::as_abstract: initial states\",\"span\":{\"file\":0,\"hi\":2622,\"lo\":2575}},{\"formula\":{\"State\":[9,[]]},\"locals\":[],\"name\":\"refines increment_racy::main via State::as_racy: initial states\",\"span\":{\"file\":0,\"hi\":2671,\"lo\":2632}}]").toOption.getD Lean.Json.null),
                 fairness := ((Lean.Json.parse "[]").toOption.getD Lean.Json.null),
                 symmetry := [],
                 view := none,
                 deadlock := false,
                 terminal := none,
                 fair := [],
                 refinements := [{ map := 0, init := 4, next := 5, fairness := [] },
                                 { map := 1, init := 6, next := 9, fairness := [] }] } }
def k : Nat := 1
def file : File :=
    { st := #[SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)],
                 SpockIR.Val.ctor 6 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)],
                 SpockIR.Val.ctor 6 1 [SpockIR.Val.int 1]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)],
                 SpockIR.Val.ctor 6 1 [SpockIR.Val.int 2]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.int 1,
                 SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)],
                 SpockIR.Val.ctor 6 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.int 1,
                 SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)],
                 SpockIR.Val.ctor 6 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.int 1,
                 SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 1)],
                 SpockIR.Val.ctor 6 1 [SpockIR.Val.int 2]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.int 1,
                 SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 1), (SpockIR.Val.int 2, SpockIR.Val.int 0)],
                 SpockIR.Val.ctor 6 1 [SpockIR.Val.int 1]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.int 2,
                 SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 1)],
                 SpockIR.Val.ctor 6 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.int 2,
                 SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 1), (SpockIR.Val.int 2, SpockIR.Val.int 0)],
                 SpockIR.Val.ctor 6 0 []]],
      rep := #[SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                  SpockIR.Val.int 0,
                  SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                  SpockIR.Val.int 0,
                  SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                  SpockIR.Val.int 0,
                  SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                  SpockIR.Val.int 1,
                  SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                  SpockIR.Val.int 1,
                  SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                  SpockIR.Val.int 1,
                  SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 1)]],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                  SpockIR.Val.int 1,
                  SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 1), (SpockIR.Val.int 2, SpockIR.Val.int 0)]],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                  SpockIR.Val.int 2,
                  SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 1)]],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                  SpockIR.Val.int 2,
                  SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 1), (SpockIR.Val.int 2, SpockIR.Val.int 0)]]],
      ini := #[0],
      tgt := #[#[1, 2], #[3], #[4], #[5], #[6], #[7], #[8], #[], #[]],
      seg := #[#[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.int 0,
                     SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.int 0,
                     SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]]],
                 [SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.int 0,
                     SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.int 0,
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.int 0,
                     SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.int 1,
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.int 0,
                     SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.int 1,
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.int 1,
                     SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.int 1,
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 1)]]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.int 1,
                     SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 0)]],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.int 1,
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.int 1), (SpockIR.Val.int 2, SpockIR.Val.int 0)]]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.int 1,
                     SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 1)]],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.int 2,
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.int 0), (SpockIR.Val.int 2, SpockIR.Val.int 1)]]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.int 1,
                     SpockIR.Val.map [(SpockIR.Val.int 1, SpockIR.Val.int 1), (SpockIR.Val.int 2, SpockIR.Val.int 0)]],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.int 2,
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.int 1), (SpockIR.Val.int 2, SpockIR.Val.int 0)]]]],
               #[], #[]],
      wit := #[#[#[], #[]], #[#[]], #[#[]], #[#[]], #[#[]], #[#[]], #[#[]], #[], #[]],
      q := #[],
      levels := #[],
      depth := 0 }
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
theorem fairness : fairShape prog k = some ([], []) := by decide +kernel
end IncrementLockedRacy
