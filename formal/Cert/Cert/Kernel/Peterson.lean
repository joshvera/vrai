import Cert.SubAction
import Cert.FairShape
/-! Written by `spockcert --lean`: a certificate and its program as Lean terms, checked by
the kernel (`decide +kernel`). The certificate is for refinement 0 of 1 (refines lock::main via State::as_lock). -/
open SpockIR SpockCert
namespace Peterson
def prog : Program :=
    { tys := #[SpockIR.Ty.bool, SpockIR.Ty.int, SpockIR.Ty.range 0 1, SpockIR.Ty.defn 0, SpockIR.Ty.map 2 3,
               SpockIR.Ty.map 2 0, SpockIR.Ty.defn 2, SpockIR.Ty.map 2 6, SpockIR.Ty.range 2 0, SpockIR.Ty.defn 1,
               SpockIR.Ty.defn 3, SpockIR.Ty.set 3, SpockIR.Ty.set 6],
      types := #[{ name := "Pc",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "A0", fields := [] },
                              { name := "A1", fields := [] },
                              { name := "A2", fields := [] },
                              { name := "A3", fields := [] },
                              { name := "Cs", fields := [] },
                              { name := "A4", fields := [] }] },
                 { name := "State",
                   kind := SpockIR.TypeDefKind.struct
                             [{ name := "pc", ty := 4 }, { name := "c", ty := 5 }, { name := "turn", ty := 2 }] },
                 { name := "lock::Pc",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "L0", fields := [] },
                              { name := "L1", fields := [] },
                              { name := "Cs", fields := [] },
                              { name := "L2", fields := [] }] },
                 { name := "lock::State",
                   kind := SpockIR.TypeDefKind.struct [{ name := "pc", ty := 7 }, { name := "lock", ty := 8 }] }],
      consts := #[{ name := "1", ty := 1, locals := [], value := some (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1) },
                  { name := "2", ty := 1, locals := [], value := some (SpockIR.Expr.mk (SpockIR.ExprKind.int 2) 1) },
                  { name := "0", ty := 1, locals := [], value := some (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1) }],
      fns := #[{ name := "other",
                 params := 1,
                 locals := [{ name := "p", ty := 1 }],
                 ret := 1,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.ite
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.binary
                                 (SpockIR.BinOp.eq)
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 1)
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                               0)
                             (SpockIR.Expr.mk (SpockIR.ExprKind.int 2) 1)
                             (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                           1,
                 recursive := false },
               { name := "State::lock_cs",
                 params := 2,
                 locals := [{ name := "self", ty := 9 }, { name := "p", ty := 2 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.binary
                             (SpockIR.BinOp.mem)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.index
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9) 0)
                                   4)
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                               3)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.set
                                 [SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 4 []) 3,
                                  SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 5 []) 3])
                               11))
                           0,
                 recursive := false },
               { name := "State::inv",
                 params := 1,
                 locals := [{ name := "self", ty := 9 },
                            { name := "p", ty := 2 },
                            { name := "p", ty := 2 },
                            { name := "i", ty := 2 },
                            { name := "j", ty := 2 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.binary
                             (SpockIR.BinOp.and)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.binary
                                 (SpockIR.BinOp.and)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.quant
                                     false
                                     [(1, SpockIR.Domain.type 2)]
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.index
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.field
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                                                 1)
                                               5)
                                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                           0)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.binary
                                             (SpockIR.BinOp.mem)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.index
                                                 (SpockIR.Expr.mk
                                                   (SpockIR.ExprKind.field
                                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                                                     0)
                                                   4)
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                               3)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.set
                                                 [SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 2 []) 3,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 3 []) 3,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 4 []) 3,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 5 []) 3])
                                               11))
                                           0))
                                       0))
                                   0)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.quant
                                     false
                                     [(2, SpockIR.Domain.type 2)]
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.implies)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.call
                                             1
                                             [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9,
                                              SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2])
                                           0)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.binary
                                             (SpockIR.BinOp.or)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.binary
                                                 (SpockIR.BinOp.eq)
                                                 (SpockIR.Expr.mk
                                                   (SpockIR.ExprKind.field
                                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                                                     2)
                                                   2)
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2))
                                               0)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.binary
                                                 (SpockIR.BinOp.mem)
                                                 (SpockIR.Expr.mk
                                                   (SpockIR.ExprKind.index
                                                     (SpockIR.Expr.mk
                                                       (SpockIR.ExprKind.field
                                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                                                         0)
                                                       4)
                                                     (SpockIR.Expr.mk
                                                       (SpockIR.ExprKind.call
                                                         0
                                                         [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2])
                                                       1))
                                                   3)
                                                 (SpockIR.Expr.mk
                                                   (SpockIR.ExprKind.set
                                                     [SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 0 []) 3,
                                                      SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 1 []) 3,
                                                      SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 2 []) 3])
                                                   11))
                                               0))
                                           0))
                                       0))
                                   0))
                               0)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.quant
                                 false
                                 [(3, SpockIR.Domain.type 2), (4, SpockIR.Domain.type 2)]
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.implies)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.ne)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 2)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 2))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.unary
                                         (SpockIR.UnOp.not)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.binary
                                             (SpockIR.BinOp.and)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.call
                                                 1
                                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 2])
                                               0)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.call
                                                 1
                                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 2])
                                               0))
                                           0))
                                       0))
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "State::as_lock",
                 params := 1,
                 locals := [{ name := "self", ty := 9 },
                            { name := "p", ty := 2 },
                            { name := "taken", ty := 0 },
                            { name := "p", ty := 2 }],
                 ret := 10,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.quant
                                 true
                                 [(1, SpockIR.Domain.type 2)]
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call
                                     1
                                     [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                   0))
                               0)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.struct
                                 3
                                 [SpockIR.Expr.mk
                                    (SpockIR.ExprKind.mapOf
                                      3
                                      (SpockIR.Domain.type 2)
                                      (SpockIR.Expr.mk
                                        (SpockIR.ExprKind.call
                                          4
                                          [SpockIR.Expr.mk
                                             (SpockIR.ExprKind.index
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.field
                                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                                                   0)
                                                 4)
                                               (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 2))
                                             3])
                                        6))
                                    7,
                                  SpockIR.Expr.mk
                                    (SpockIR.ExprKind.ite
                                      (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 0)
                                      (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1)
                                      (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                                    1])
                               10))
                           10,
                 recursive := false },
               { name := "as_lock_pc",
                 params := 1,
                 locals := [{ name := "pc", ty := 3 }],
                 ret := 6,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.match_
                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3)
                             [(SpockIR.Pattern.ctor 0 0 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 6),
                              (SpockIR.Pattern.or
                                 [SpockIR.Pattern.ctor 0 1 [],
                                  SpockIR.Pattern.ctor 0 2 [],
                                  SpockIR.Pattern.ctor 0 3 []],
                               SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 1 []) 6),
                              (SpockIR.Pattern.ctor 0 4 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 2 []) 6),
                              (SpockIR.Pattern.ctor 0 5 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 3 []) 6)])
                           6,
                 recursive := false },
               { name := "lock::State::lock_cs",
                 params := 2,
                 locals := [{ name := "self", ty := 10 }, { name := "p", ty := 2 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.binary
                             (SpockIR.BinOp.mem)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.index
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10) 0)
                                   7)
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                               6)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.set
                                 [SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 2 []) 6,
                                  SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 3 []) 6])
                               12))
                           0,
                 recursive := false },
               { name := "lock::State::lock_inv",
                 params := 1,
                 locals := [{ name := "self", ty := 10 },
                            { name := "i", ty := 2 },
                            { name := "j", ty := 2 },
                            { name := "p", ty := 2 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.binary
                             (SpockIR.BinOp.and)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.quant
                                 false
                                 [(1, SpockIR.Domain.type 2), (2, SpockIR.Domain.type 2)]
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.implies)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.ne)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.unary
                                         (SpockIR.UnOp.not)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.binary
                                             (SpockIR.BinOp.and)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.call
                                                 5
                                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                               0)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.call
                                                 5
                                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2])
                                               0))
                                           0))
                                       0))
                                   0))
                               0)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.binary
                                 (SpockIR.BinOp.implies)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.quant
                                     true
                                     [(3, SpockIR.Domain.type 2)]
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.call
                                         5
                                         [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10,
                                          SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 2])
                                       0))
                                   0)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10) 1)
                                       8)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1))
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "refines lock::main via State::as_lock",
                 params := 2,
                 locals := [{ name := "self", ty := 9 },
                            { name := "next", ty := 9 },
                            { name := "mapped", ty := 10 },
                            { name := "mapped_next", ty := 10 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 3 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9])
                               10)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.let_
                                 3
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call 3 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 9])
                                   10)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.or)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 10)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 10))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.enabled
                                         6
                                         [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 10,
                                          SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 10])
                                       0))
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "refines lock::main via State::as_lock (initial states)",
                 params := 1,
                 locals := [{ name := "self", ty := 9 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.enabled
                             7
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.call 3 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9])
                                10])
                           0,
                 recursive := false }],
      actions := #[{ name := "State::init",
                     params := 0,
                     locals := [{ name := "p", ty := 2 }, { name := "p", ty := 2 }],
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
                                    SpockIR.Expr.mk
                                      (SpockIR.ExprKind.mapOf
                                        1
                                        (SpockIR.Domain.type 2)
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.bool false) 0))
                                      5,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1])
                                 9) },
                   { name := "State::step",
                     params := 2,
                     locals := [{ name := "self", ty := 9 }, { name := "p", ty := 2 }],
                     body := SpockIR.Step.match_
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.index
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9) 0)
                                     4)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                 3)
                               [(SpockIR.Pattern.ctor 0 0 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                                       [([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 1 []) 3)])
                                     9)),
                                (SpockIR.Pattern.ctor 0 1 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                                       [([SpockIR.PathStep.field 1,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.bool true) 0),
                                        ([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 2 []) 3)])
                                     9)),
                                (SpockIR.Pattern.ctor 0 2 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                                       [([SpockIR.PathStep.field 2],
                                         SpockIR.Expr.mk
                                           (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                           1),
                                        ([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 3 []) 3)])
                                     9)),
                                (SpockIR.Pattern.ctor 0 3 [],
                                 SpockIR.Step.ite
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.binary
                                       (SpockIR.BinOp.or)
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.unary
                                           (SpockIR.UnOp.not)
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.index
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.field
                                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                                                   1)
                                                 5)
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.call
                                                   0
                                                   [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                                 1))
                                             0))
                                         0)
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.binary
                                           (SpockIR.BinOp.eq)
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9) 2)
                                             2)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                         0))
                                     0)
                                   (SpockIR.Step.yield
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.update
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                                         [([SpockIR.PathStep.field 0,
                                            SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                           SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 4 []) 3)])
                                       9))
                                   (SpockIR.Step.stop)),
                                (SpockIR.Pattern.ctor 0 4 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                                       [([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 5 []) 3)])
                                     9)),
                                (SpockIR.Pattern.ctor 0 5 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9)
                                       [([SpockIR.PathStep.field 1,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.bool false) 0),
                                        ([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 0 []) 3)])
                                     9))] },
                   { name := "State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 9 }, { name := "p", ty := 2 }, { name := "(step)", ty := 9 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.type 2)
                               (SpockIR.Step.bind
                                 2
                                 1
                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 9,
                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 9))) },
                   { name := "lock::State::init",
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
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 6))
                                      7,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1])
                                 10) },
                   { name := "lock::State::step",
                     params := 2,
                     locals := [{ name := "self", ty := 10 }, { name := "p", ty := 2 }],
                     body := SpockIR.Step.match_
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.index
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10) 0)
                                     7)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                 6)
                               [(SpockIR.Pattern.ctor 2 0 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10)
                                       [([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 1 []) 6)])
                                     10)),
                                (SpockIR.Pattern.ctor 2 1 [],
                                 SpockIR.Step.ite
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.binary
                                       (SpockIR.BinOp.eq)
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10) 1)
                                         8)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                                     0)
                                   (SpockIR.Step.yield
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.update
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10)
                                         [([SpockIR.PathStep.field 1], SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1),
                                          ([SpockIR.PathStep.field 0,
                                            SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                           SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 2 []) 6)])
                                       10))
                                   (SpockIR.Step.stop)),
                                (SpockIR.Pattern.ctor 2 2 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10)
                                       [([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 3 []) 6)])
                                     10)),
                                (SpockIR.Pattern.ctor 2 3 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10)
                                       [([SpockIR.PathStep.field 1], SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1),
                                        ([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 6)])
                                     10))] },
                   { name := "lock::State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 10 }, { name := "p", ty := 2 }, { name := "(step)", ty := 10 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.type 2)
                               (SpockIR.Step.bind
                                 2
                                 4
                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10,
                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 10))) },
                   { name := "lock::State::next (to a state)",
                     params := 2,
                     locals := [{ name := "arg", ty := 10 },
                                { name := "target", ty := 10 },
                                { name := "step", ty := 10 }],
                     body := SpockIR.Step.bind
                               2
                               5
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10]
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 10)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 10))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 10))
                                 (SpockIR.Step.stop)) },
                   { name := "lock::State::init (to a state)",
                     params := 1,
                     locals := [{ name := "target", ty := 10 }, { name := "step", ty := 10 }],
                     body := SpockIR.Step.bind
                               1
                               3
                               []
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 10)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 10))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 10))
                                 (SpockIR.Step.stop)) }],
      state := 1,
      model := { name := "two_procs",
                 init := 0,
                 next := 2,
                 hidden := [],
                 log := none,
                 assumptions := [],
                 invariants := [2],
                 inductive_ := [],
                 stepProperties := [7],
                 constraints := [],
                 stepConstraints := [],
                 properties := ((Lean.Json.parse "[{\"formula\":{\"State\":[8,[]]},\"locals\":[],\"name\":\"refines lock::main via State::as_lock: initial states\",\"span\":{\"file\":0,\"hi\":2454,\"lo\":2425}}]").toOption.getD Lean.Json.null),
                 fairness := ((Lean.Json.parse "[]").toOption.getD Lean.Json.null),
                 symmetry := [],
                 view := none,
                 deadlock := true,
                 terminal := none,
                 fair := [],
                 refinements := [{ map := 3, init := 3, next := 5, fairness := [] }] } }
def k : Nat := 0
def file : File :=
    { st := #[SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 3 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 4 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 3 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 4 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 5 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 4 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 3 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 4 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 5 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 5 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 4 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 3 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 3 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 4 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 5 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 5 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 4 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 3 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 4 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 5 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 5 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 3 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 1],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 5 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 1 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 2],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 0 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 0 2 [])],
                 SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.int 2]],
      rep := #[SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                  SpockIR.Val.int 0],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 3
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                  SpockIR.Val.int 1]],
      ini := #[0],
      tgt := #[#[1, 2], #[3, 4], #[4, 5], #[6, 7], #[7, 8], #[8, 9], #[10, 11], #[11, 12], #[12, 13], #[13, 14],
               #[15, 16], #[16, 17], #[17, 18], #[18, 19], #[19, 20], #[21, 22], #[22, 23], #[24], #[25], #[26, 27],
               #[27, 0], #[28, 29], #[29, 30], #[30, 31], #[31], #[32], #[32, 33], #[33, 1], #[34, 35], #[35, 36],
               #[36, 37], #[37], #[38], #[38, 3], #[6, 39], #[39, 40], #[40, 9], #[9], #[6], #[11, 41], #[41, 13],
               #[17, 18]],
      seg := #[#[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 0]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 0]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                     SpockIR.Val.int 0]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                     SpockIR.Val.int 0]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                     SpockIR.Val.int 0]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                     SpockIR.Val.int 0],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    3
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                     SpockIR.Val.int 1]]]],
      wit := #[#[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]],
               #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]],
               #[#[], #[]], #[#[]], #[#[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[]],
               #[#[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[]], #[#[]], #[#[], #[]],
               #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[]], #[#[]], #[#[], #[]], #[#[], #[]], #[#[], #[]]],
      q := #[],
      levels := #[],
      depth := 0 }
theorem part_0 : certifySubPartIR prog k file 6 0 = true := by decide +kernel
theorem part_1 : certifySubPartIR prog k file 6 1 = true := by decide +kernel
theorem part_2 : certifySubPartIR prog k file 6 2 = true := by decide +kernel
theorem part_3 : certifySubPartIR prog k file 6 3 = true := by decide +kernel
theorem part_4 : certifySubPartIR prog k file 6 4 = true := by decide +kernel
theorem part_5 : certifySubPartIR prog k file 6 5 = true := by decide +kernel
theorem check : certifyIR prog k file = true :=
  certifyIR_of_subParts (n := 6) (by decide) fun j hj =>
    if h0 : j = 0 then h0 ▸ part_0 else
    if h1 : j = 1 then h1 ▸ part_1 else
    if h2 : j = 2 then h2 ▸ part_2 else
    if h3 : j = 3 then h3 ▸ part_3 else
    if h4 : j = 4 then h4 ▸ part_4 else
    if h5 : j = 5 then h5 ▸ part_5 else
    absurd hj (by omega)
/-- The refinement, over `Act.Run`, as a kernel-checked theorem. -/
theorem refines : type_of% (certifyIR_sound check) := certifyIR_sound check
/-- The fairness `refines` is about: the strengths (`true` = strong) of the spec's fairness
instances and of the model's helpers. Two empty lists make `refines` a safety theorem. -/
theorem fairness : fairShape prog k = some ([], []) := by decide +kernel
end Peterson
