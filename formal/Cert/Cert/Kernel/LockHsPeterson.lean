import Cert.SubAction
import Cert.FairShape
/-! Written by `spockcert --lean`: a certificate and its program as Lean terms, checked by
the kernel (`decide +kernel`). The certificate is for refinement 1 of 2 (refines peterson::main via State::as_peterson). -/
open SpockIR SpockCert
namespace LockHsPeterson
def prog : Program :=
    { tys := #[SpockIR.Ty.bool, SpockIR.Ty.int, SpockIR.Ty.range 0 1, SpockIR.Ty.defn 2, SpockIR.Ty.map 2 3,
               SpockIR.Ty.range 2 0, SpockIR.Ty.defn 0, SpockIR.Ty.defn 4, SpockIR.Ty.map 2 7, SpockIR.Ty.map 2 0,
               SpockIR.Ty.defn 6, SpockIR.Ty.map 2 10, SpockIR.Ty.defn 1, SpockIR.Ty.defn 3, SpockIR.Ty.defn 5,
               SpockIR.Ty.defn 7, SpockIR.Ty.set 3, SpockIR.Ty.set 7, SpockIR.Ty.set 10],
      types := #[{ name := "Stutter",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "Top", fields := [] },
                              { name := "Stuttering",
                                fields := [{ name := "ctxt", ty := 2 }, { name := "val", ty := 2 }] }] },
                 { name := "State",
                   kind := SpockIR.TypeDefKind.struct
                             [{ name := "pc", ty := 4 },
                              { name := "lock", ty := 5 },
                              { name := "h_turn", ty := 2 },
                              { name := "s", ty := 6 }] },
                 { name := "lock::Pc",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "L0", fields := [] },
                              { name := "L1", fields := [] },
                              { name := "Cs", fields := [] },
                              { name := "L2", fields := [] }] },
                 { name := "lock::State",
                   kind := SpockIR.TypeDefKind.struct [{ name := "pc", ty := 4 }, { name := "lock", ty := 5 }] },
                 { name := "peterson::Pc",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "A0", fields := [] },
                              { name := "A1", fields := [] },
                              { name := "A2", fields := [] },
                              { name := "A3", fields := [] },
                              { name := "Cs", fields := [] },
                              { name := "A4", fields := [] }] },
                 { name := "peterson::State",
                   kind := SpockIR.TypeDefKind.struct
                             [{ name := "pc", ty := 8 }, { name := "c", ty := 9 }, { name := "turn", ty := 2 }] },
                 { name := "peterson::lock::Pc",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "L0", fields := [] },
                              { name := "L1", fields := [] },
                              { name := "Cs", fields := [] },
                              { name := "L2", fields := [] }] },
                 { name := "peterson::lock::State",
                   kind := SpockIR.TypeDefKind.struct [{ name := "pc", ty := 11 }, { name := "lock", ty := 5 }] }],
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
               { name := "State::stutters",
                 params := 3,
                 locals := [{ name := "self", ty := 12 },
                            { name := "p", ty := 2 },
                            { name := "left", ty := 1 },
                            { name := "ctxt", ty := 2 },
                            { name := "val", ty := 2 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.match_
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12) 3)
                               6)
                             [(SpockIR.Pattern.ctor 0 0 [], SpockIR.Expr.mk (SpockIR.ExprKind.bool false) 0),
                              (SpockIR.Pattern.ctor 0 1 [SpockIR.Pattern.bind 3, SpockIR.Pattern.bind 4],
                               SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.and)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.binary
                                       (SpockIR.BinOp.eq)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 2)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                     0)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.binary
                                       (SpockIR.BinOp.eq)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 2)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 1))
                                     0))
                                 0)])
                           0,
                 recursive := false },
               { name := "State::inv_hs",
                 params := 1,
                 locals := [{ name := "self", ty := 12 }, { name := "p", ty := 2 }, { name := "p", ty := 2 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.binary
                             (SpockIR.BinOp.and)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.quant
                                 false
                                 [(1, SpockIR.Domain.type 2)]
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.implies)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.or)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.call
                                             1
                                             [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12,
                                              SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2,
                                              SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1])
                                           0)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.call
                                             1
                                             [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12,
                                              SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2,
                                              SpockIR.Expr.mk (SpockIR.ExprKind.int 2) 1])
                                           0))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.index
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.field
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12)
                                                 0)
                                               4)
                                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                           3)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 2 []) 3))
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
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.or)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.binary
                                             (SpockIR.BinOp.or)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.binary
                                                 (SpockIR.BinOp.eq)
                                                 (SpockIR.Expr.mk
                                                   (SpockIR.ExprKind.index
                                                     (SpockIR.Expr.mk
                                                       (SpockIR.ExprKind.field
                                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12)
                                                         0)
                                                       4)
                                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2))
                                                   3)
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 3 []) 3))
                                               0)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.binary
                                                 (SpockIR.BinOp.and)
                                                 (SpockIR.Expr.mk
                                                   (SpockIR.ExprKind.binary
                                                     (SpockIR.BinOp.eq)
                                                     (SpockIR.Expr.mk
                                                       (SpockIR.ExprKind.index
                                                         (SpockIR.Expr.mk
                                                           (SpockIR.ExprKind.field
                                                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12)
                                                             0)
                                                           4)
                                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2))
                                                       3)
                                                     (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 2 []) 3))
                                                   0)
                                                 (SpockIR.Expr.mk
                                                   (SpockIR.ExprKind.binary
                                                     (SpockIR.BinOp.eq)
                                                     (SpockIR.Expr.mk
                                                       (SpockIR.ExprKind.field
                                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12)
                                                         3)
                                                       6)
                                                     (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 0 []) 6))
                                                   0))
                                               0))
                                           0)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.call
                                             1
                                             [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12,
                                              SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2,
                                              SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1])
                                           0))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12) 2)
                                           2)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2])
                                           1))
                                       0))
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "State::lock_inv",
                 params := 1,
                 locals := [{ name := "self", ty := 12 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.call
                             9
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.call 4 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12])
                                13])
                           0,
                 recursive := false },
               { name := "State::as_lock",
                 params := 1,
                 locals := [{ name := "self", ty := 12 }],
                 ret := 13,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.struct
                             3
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12) 0)
                                4,
                              SpockIR.Expr.mk
                                (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12) 1)
                                5])
                           13,
                 recursive := false },
               { name := "State::as_peterson",
                 params := 1,
                 locals := [{ name := "self", ty := 12 },
                            { name := "p", ty := 2 },
                            { name := "pc", ty := 8 },
                            { name := "p", ty := 2 }],
                 ret := 14,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.mapOf
                                 1
                                 (SpockIR.Domain.type 2)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call
                                     7
                                     [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2,
                                      SpockIR.Expr.mk
                                        (SpockIR.ExprKind.index
                                          (SpockIR.Expr.mk
                                            (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12) 0)
                                            4)
                                          (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                        3,
                                      SpockIR.Expr.mk
                                        (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12) 3)
                                        6])
                                   7))
                               8)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.struct
                                 5
                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8,
                                  SpockIR.Expr.mk
                                    (SpockIR.ExprKind.mapOf
                                      3
                                      (SpockIR.Domain.type 2)
                                      (SpockIR.Expr.mk
                                        (SpockIR.ExprKind.call
                                          6
                                          [SpockIR.Expr.mk
                                             (SpockIR.ExprKind.index
                                               (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 8)
                                               (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 2))
                                             7])
                                        0))
                                    9,
                                  SpockIR.Expr.mk
                                    (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12) 2)
                                    2])
                               14))
                           14,
                 recursive := false },
               { name := "c_translation",
                 params := 1,
                 locals := [{ name := "label", ty := 7 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.match_
                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7)
                             [(SpockIR.Pattern.or
                                 [SpockIR.Pattern.ctor 4 2 [],
                                  SpockIR.Pattern.ctor 4 3 [],
                                  SpockIR.Pattern.ctor 4 4 [],
                                  SpockIR.Pattern.ctor 4 5 []],
                               SpockIR.Expr.mk (SpockIR.ExprKind.bool true) 0),
                              (SpockIR.Pattern.or [SpockIR.Pattern.ctor 4 0 [], SpockIR.Pattern.ctor 4 1 []],
                               SpockIR.Expr.mk (SpockIR.ExprKind.bool false) 0)])
                           0,
                 recursive := false },
               { name := "pc_translation",
                 params := 3,
                 locals := [{ name := "p", ty := 2 },
                            { name := "label", ty := 3 },
                            { name := "s", ty := 6 },
                            { name := "ctxt", ty := 2 },
                            { name := "val", ty := 2 }],
                 ret := 7,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.match_
                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 3)
                             [(SpockIR.Pattern.ctor 2 0 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 0 []) 7),
                              (SpockIR.Pattern.ctor 2 1 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 1 []) 7),
                              (SpockIR.Pattern.ctor 2 3 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 5 []) 7),
                              (SpockIR.Pattern.ctor 2 2 [],
                               SpockIR.Expr.mk
                                 (SpockIR.ExprKind.match_
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 6)
                                   [(SpockIR.Pattern.ctor 0 0 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 4 []) 7),
                                    (SpockIR.Pattern.ctor 0 1 [SpockIR.Pattern.bind 3, SpockIR.Pattern.bind 4],
                                     SpockIR.Expr.mk
                                       (SpockIR.ExprKind.ite
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.binary
                                             (SpockIR.BinOp.ne)
                                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 2)
                                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 2))
                                           0)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 4 []) 7)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.ite
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.binary
                                                 (SpockIR.BinOp.eq)
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 2)
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.int 2) 1))
                                               0)
                                             (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 2 []) 7)
                                             (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 3 []) 7))
                                           7))
                                       7)])
                                 7)])
                           7,
                 recursive := false },
               { name := "lock::State::lock_cs",
                 params := 2,
                 locals := [{ name := "self", ty := 13 }, { name := "p", ty := 2 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.binary
                             (SpockIR.BinOp.mem)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.index
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13) 0)
                                   4)
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                               3)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.set
                                 [SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 2 []) 3,
                                  SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 3 []) 3])
                               16))
                           0,
                 recursive := false },
               { name := "lock::State::lock_inv",
                 params := 1,
                 locals := [{ name := "self", ty := 13 },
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
                                                 8
                                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                               0)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.call
                                                 8
                                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13,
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
                                         8
                                         [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13,
                                          SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 2])
                                       0))
                                   0)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13) 1)
                                       5)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1))
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "peterson::other",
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
               { name := "peterson::State::lock_cs",
                 params := 2,
                 locals := [{ name := "self", ty := 14 }, { name := "p", ty := 2 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.binary
                             (SpockIR.BinOp.mem)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.index
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14) 0)
                                   8)
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                               7)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.set
                                 [SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 4 []) 7,
                                  SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 5 []) 7])
                               17))
                           0,
                 recursive := false },
               { name := "peterson::State::inv",
                 params := 1,
                 locals := [{ name := "self", ty := 14 },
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
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                                 1)
                                               9)
                                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                           0)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.binary
                                             (SpockIR.BinOp.mem)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.index
                                                 (SpockIR.Expr.mk
                                                   (SpockIR.ExprKind.field
                                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                                     0)
                                                   8)
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                               7)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.set
                                                 [SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 2 []) 7,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 3 []) 7,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 4 []) 7,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 5 []) 7])
                                               17))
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
                                             11
                                             [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14,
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
                                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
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
                                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                                         0)
                                                       8)
                                                     (SpockIR.Expr.mk
                                                       (SpockIR.ExprKind.call
                                                         10
                                                         [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2])
                                                       1))
                                                   7)
                                                 (SpockIR.Expr.mk
                                                   (SpockIR.ExprKind.set
                                                     [SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 0 []) 7,
                                                      SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 1 []) 7,
                                                      SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 2 []) 7])
                                                   17))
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
                                                 11
                                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 2])
                                               0)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.call
                                                 11
                                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 2])
                                               0))
                                           0))
                                       0))
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "peterson::State::as_lock",
                 params := 1,
                 locals := [{ name := "self", ty := 14 },
                            { name := "p", ty := 2 },
                            { name := "taken", ty := 0 },
                            { name := "p", ty := 2 }],
                 ret := 15,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.quant
                                 true
                                 [(1, SpockIR.Domain.type 2)]
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call
                                     11
                                     [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                   0))
                               0)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.struct
                                 7
                                 [SpockIR.Expr.mk
                                    (SpockIR.ExprKind.mapOf
                                      3
                                      (SpockIR.Domain.type 2)
                                      (SpockIR.Expr.mk
                                        (SpockIR.ExprKind.call
                                          14
                                          [SpockIR.Expr.mk
                                             (SpockIR.ExprKind.index
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.field
                                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                                   0)
                                                 8)
                                               (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 2))
                                             7])
                                        10))
                                    11,
                                  SpockIR.Expr.mk
                                    (SpockIR.ExprKind.ite
                                      (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 0)
                                      (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1)
                                      (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                                    1])
                               15))
                           15,
                 recursive := false },
               { name := "peterson::as_lock_pc",
                 params := 1,
                 locals := [{ name := "pc", ty := 7 }],
                 ret := 10,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.match_
                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 7)
                             [(SpockIR.Pattern.ctor 4 0 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 0 []) 10),
                              (SpockIR.Pattern.or
                                 [SpockIR.Pattern.ctor 4 1 [],
                                  SpockIR.Pattern.ctor 4 2 [],
                                  SpockIR.Pattern.ctor 4 3 []],
                               SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 1 []) 10),
                              (SpockIR.Pattern.ctor 4 4 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 2 []) 10),
                              (SpockIR.Pattern.ctor 4 5 [], SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 3 []) 10)])
                           10,
                 recursive := false },
               { name := "peterson::lock::State::lock_cs",
                 params := 2,
                 locals := [{ name := "self", ty := 15 }, { name := "p", ty := 2 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.binary
                             (SpockIR.BinOp.mem)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.index
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15) 0)
                                   11)
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                               10)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.set
                                 [SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 2 []) 10,
                                  SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 3 []) 10])
                               18))
                           0,
                 recursive := false },
               { name := "peterson::lock::State::lock_inv",
                 params := 1,
                 locals := [{ name := "self", ty := 15 },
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
                                                 15
                                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15,
                                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                               0)
                                             (SpockIR.Expr.mk
                                               (SpockIR.ExprKind.call
                                                 15
                                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15,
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
                                         15
                                         [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15,
                                          SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 2])
                                       0))
                                   0)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15) 1)
                                       5)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1))
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "refines lock::main via State::as_lock",
                 params := 2,
                 locals := [{ name := "self", ty := 12 },
                            { name := "next", ty := 12 },
                            { name := "mapped", ty := 13 },
                            { name := "mapped_next", ty := 13 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 4 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12])
                               13)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.let_
                                 3
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call 4 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 12])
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
               { name := "refines lock::main via State::as_lock (initial states)",
                 params := 1,
                 locals := [{ name := "self", ty := 12 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.enabled
                             13
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.call 4 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12])
                                13])
                           0,
                 recursive := false },
               { name := "refines peterson::main via State::as_peterson",
                 params := 2,
                 locals := [{ name := "self", ty := 12 },
                            { name := "next", ty := 12 },
                            { name := "mapped", ty := 14 },
                            { name := "mapped_next", ty := 14 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 5 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12])
                               14)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.let_
                                 3
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call 5 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 12])
                                   14)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.or)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 14)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 14))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.enabled
                                         14
                                         [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 14,
                                          SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 14])
                                       0))
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "refines peterson::main via State::as_peterson (initial states)",
                 params := 1,
                 locals := [{ name := "self", ty := 12 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.enabled
                             15
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.call 5 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12])
                                14])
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
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 3))
                                      4,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 0 []) 6])
                                 12) },
                   { name := "State::step",
                     params := 2,
                     locals := [{ name := "self", ty := 12 },
                                { name := "p", ty := 2 },
                                { name := "ctxt", ty := 2 },
                                { name := "val", ty := 2 }],
                     body := SpockIR.Step.match_
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12) 3)
                                 6)
                               [(SpockIR.Pattern.ctor 0 0 [],
                                 SpockIR.Step.match_
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.index
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12) 0)
                                         4)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                     3)
                                   [(SpockIR.Pattern.ctor 2 0 [],
                                     SpockIR.Step.yield
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.update
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12)
                                           [([SpockIR.PathStep.field 0,
                                              SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                             SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 1 []) 3)])
                                         12)),
                                    (SpockIR.Pattern.ctor 2 1 [],
                                     SpockIR.Step.ite
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.binary
                                           (SpockIR.BinOp.eq)
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12) 1)
                                             5)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                                         0)
                                       (SpockIR.Step.yield
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.update
                                             (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12)
                                             [([SpockIR.PathStep.field 1], SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1),
                                              ([SpockIR.PathStep.field 0,
                                                SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                               SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 2 []) 3),
                                              ([SpockIR.PathStep.field 3],
                                               SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.ctor
                                                   0
                                                   1
                                                   [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2,
                                                    SpockIR.Expr.mk (SpockIR.ExprKind.int 2) 1])
                                                 6)])
                                           12))
                                       (SpockIR.Step.stop)),
                                    (SpockIR.Pattern.ctor 2 2 [],
                                     SpockIR.Step.yield
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.update
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12)
                                           [([SpockIR.PathStep.field 0,
                                              SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                             SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 3 []) 3)])
                                         12)),
                                    (SpockIR.Pattern.ctor 2 3 [],
                                     SpockIR.Step.yield
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.update
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12)
                                           [([SpockIR.PathStep.field 1], SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1),
                                            ([SpockIR.PathStep.field 0,
                                              SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                             SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 3)])
                                         12))]),
                                (SpockIR.Pattern.ctor 0 1 [SpockIR.Pattern.bind 2, SpockIR.Pattern.bind 3],
                                 SpockIR.Step.ite
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.binary
                                       (SpockIR.BinOp.eq)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 2)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                     0)
                                   (SpockIR.Step.ite
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 2)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                                       0)
                                     (SpockIR.Step.yield
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.update
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12)
                                           [([SpockIR.PathStep.field 3],
                                             SpockIR.Expr.mk (SpockIR.ExprKind.ctor 0 0 []) 6)])
                                         12))
                                     (SpockIR.Step.yield
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.update
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12)
                                           [([SpockIR.PathStep.field 3],
                                             SpockIR.Expr.mk
                                               (SpockIR.ExprKind.ctor
                                                 0
                                                 1
                                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2,
                                                  SpockIR.Expr.mk
                                                    (SpockIR.ExprKind.binary
                                                      (SpockIR.BinOp.sub)
                                                      (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 2)
                                                      (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                                                    1])
                                               6),
                                            ([SpockIR.PathStep.field 2],
                                             SpockIR.Expr.mk
                                               (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                               1)])
                                         12)))
                                   (SpockIR.Step.stop))] },
                   { name := "State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 12 }, { name := "p", ty := 2 }, { name := "(step)", ty := 12 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.type 2)
                               (SpockIR.Step.bind
                                 2
                                 1
                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 12,
                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 12))) },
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
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 3))
                                      4,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1])
                                 13) },
                   { name := "lock::State::step",
                     params := 2,
                     locals := [{ name := "self", ty := 13 }, { name := "p", ty := 2 }],
                     body := SpockIR.Step.match_
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.index
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13) 0)
                                     4)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                 3)
                               [(SpockIR.Pattern.ctor 2 0 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13)
                                       [([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 1 []) 3)])
                                     13)),
                                (SpockIR.Pattern.ctor 2 1 [],
                                 SpockIR.Step.ite
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.binary
                                       (SpockIR.BinOp.eq)
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13) 1)
                                         5)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                                     0)
                                   (SpockIR.Step.yield
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.update
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13)
                                         [([SpockIR.PathStep.field 1], SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1),
                                          ([SpockIR.PathStep.field 0,
                                            SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                           SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 2 []) 3)])
                                       13))
                                   (SpockIR.Step.stop)),
                                (SpockIR.Pattern.ctor 2 2 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13)
                                       [([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 3 []) 3)])
                                     13)),
                                (SpockIR.Pattern.ctor 2 3 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13)
                                       [([SpockIR.PathStep.field 1], SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1),
                                        ([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 2 0 []) 3)])
                                     13))] },
                   { name := "lock::State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 13 }, { name := "p", ty := 2 }, { name := "(step)", ty := 13 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.type 2)
                               (SpockIR.Step.bind
                                 2
                                 4
                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13,
                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 13))) },
                   { name := "peterson::State::init",
                     params := 0,
                     locals := [{ name := "p", ty := 2 }, { name := "p", ty := 2 }],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct
                                   5
                                   [SpockIR.Expr.mk
                                      (SpockIR.ExprKind.mapOf
                                        0
                                        (SpockIR.Domain.type 2)
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 0 []) 7))
                                      8,
                                    SpockIR.Expr.mk
                                      (SpockIR.ExprKind.mapOf
                                        1
                                        (SpockIR.Domain.type 2)
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.bool false) 0))
                                      9,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1])
                                 14) },
                   { name := "peterson::State::step",
                     params := 2,
                     locals := [{ name := "self", ty := 14 }, { name := "p", ty := 2 }],
                     body := SpockIR.Step.match_
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.index
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14) 0)
                                     8)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                 7)
                               [(SpockIR.Pattern.ctor 4 0 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                       [([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 1 []) 7)])
                                     14)),
                                (SpockIR.Pattern.ctor 4 1 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                       [([SpockIR.PathStep.field 1,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.bool true) 0),
                                        ([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 2 []) 7)])
                                     14)),
                                (SpockIR.Pattern.ctor 4 2 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                       [([SpockIR.PathStep.field 2],
                                         SpockIR.Expr.mk
                                           (SpockIR.ExprKind.call 10 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                           1),
                                        ([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 3 []) 7)])
                                     14)),
                                (SpockIR.Pattern.ctor 4 3 [],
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
                                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                                   1)
                                                 9)
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.call
                                                   10
                                                   [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2])
                                                 1))
                                             0))
                                         0)
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.binary
                                           (SpockIR.BinOp.eq)
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14) 2)
                                             2)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                         0))
                                     0)
                                   (SpockIR.Step.yield
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.update
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                         [([SpockIR.PathStep.field 0,
                                            SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                           SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 4 []) 7)])
                                       14))
                                   (SpockIR.Step.stop)),
                                (SpockIR.Pattern.ctor 4 4 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                       [([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 5 []) 7)])
                                     14)),
                                (SpockIR.Pattern.ctor 4 5 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14)
                                       [([SpockIR.PathStep.field 1,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.bool false) 0),
                                        ([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 4 0 []) 7)])
                                     14))] },
                   { name := "peterson::State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 14 }, { name := "p", ty := 2 }, { name := "(step)", ty := 14 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.type 2)
                               (SpockIR.Step.bind
                                 2
                                 7
                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14,
                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 14))) },
                   { name := "peterson::lock::State::init",
                     params := 0,
                     locals := [{ name := "p", ty := 2 }],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct
                                   7
                                   [SpockIR.Expr.mk
                                      (SpockIR.ExprKind.mapOf
                                        0
                                        (SpockIR.Domain.type 2)
                                        (SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 0 []) 10))
                                      11,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1])
                                 15) },
                   { name := "peterson::lock::State::step",
                     params := 2,
                     locals := [{ name := "self", ty := 15 }, { name := "p", ty := 2 }],
                     body := SpockIR.Step.match_
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.index
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15) 0)
                                     11)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2))
                                 10)
                               [(SpockIR.Pattern.ctor 6 0 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15)
                                       [([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 1 []) 10)])
                                     15)),
                                (SpockIR.Pattern.ctor 6 1 [],
                                 SpockIR.Step.ite
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.binary
                                       (SpockIR.BinOp.eq)
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15) 1)
                                         5)
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                                     0)
                                   (SpockIR.Step.yield
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.update
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15)
                                         [([SpockIR.PathStep.field 1], SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1),
                                          ([SpockIR.PathStep.field 0,
                                            SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                           SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 2 []) 10)])
                                       15))
                                   (SpockIR.Step.stop)),
                                (SpockIR.Pattern.ctor 6 2 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15)
                                       [([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 3 []) 10)])
                                     15)),
                                (SpockIR.Pattern.ctor 6 3 [],
                                 SpockIR.Step.yield
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.update
                                       (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15)
                                       [([SpockIR.PathStep.field 1], SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1),
                                        ([SpockIR.PathStep.field 0,
                                          SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2)],
                                         SpockIR.Expr.mk (SpockIR.ExprKind.ctor 6 0 []) 10)])
                                     15))] },
                   { name := "peterson::lock::State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 15 }, { name := "p", ty := 2 }, { name := "(step)", ty := 15 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.type 2)
                               (SpockIR.Step.bind
                                 2
                                 10
                                 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15,
                                  SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2]
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 15))) },
                   { name := "lock::State::next (to a state)",
                     params := 2,
                     locals := [{ name := "arg", ty := 13 },
                                { name := "target", ty := 13 },
                                { name := "step", ty := 13 }],
                     body := SpockIR.Step.bind
                               2
                               5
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
                   { name := "lock::State::init (to a state)",
                     params := 1,
                     locals := [{ name := "target", ty := 13 }, { name := "step", ty := 13 }],
                     body := SpockIR.Step.bind
                               1
                               3
                               []
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 13)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 13))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 13))
                                 (SpockIR.Step.stop)) },
                   { name := "peterson::State::next (to a state)",
                     params := 2,
                     locals := [{ name := "arg", ty := 14 },
                                { name := "target", ty := 14 },
                                { name := "step", ty := 14 }],
                     body := SpockIR.Step.bind
                               2
                               8
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14]
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 14)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 14))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 14))
                                 (SpockIR.Step.stop)) },
                   { name := "peterson::State::init (to a state)",
                     params := 1,
                     locals := [{ name := "target", ty := 14 }, { name := "step", ty := 14 }],
                     body := SpockIR.Step.bind
                               1
                               6
                               []
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 14)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 14))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 14))
                                 (SpockIR.Step.stop)) }],
      state := 1,
      model := { name := "two_procs",
                 init := 0,
                 next := 2,
                 hidden := [],
                 log := none,
                 assumptions := [],
                 invariants := [2, 3],
                 inductive_ := [],
                 stepProperties := [17, 19],
                 constraints := [],
                 stepConstraints := [],
                 properties := ((Lean.Json.parse "[{\"formula\":{\"State\":[18,[]]},\"locals\":[],\"name\":\"refines lock::main via State::as_lock: initial states\",\"span\":{\"file\":0,\"hi\":4312,\"lo\":4283}},{\"formula\":{\"State\":[20,[]]},\"locals\":[],\"name\":\"refines peterson::main via State::as_peterson: initial states\",\"span\":{\"file\":0,\"hi\":4351,\"lo\":4314}}]").toOption.getD Lean.Json.null),
                 fairness := ((Lean.Json.parse "[]").toOption.getD Lean.Json.null),
                 symmetry := [],
                 view := none,
                 deadlock := true,
                 terminal := none,
                 fair := [],
                 refinements := [{ map := 4, init := 3, next := 5, fairness := [] },
                                 { map := 5, init := 6, next := 8, fairness := [] }] } }
def k : Nat := 1
def file : File :=
    { st := #[SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                 SpockIR.Val.int 1,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                 SpockIR.Val.int 1,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                 SpockIR.Val.int 1,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 1 [SpockIR.Val.int 1, SpockIR.Val.int 2]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                 SpockIR.Val.int 1,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 1 [SpockIR.Val.int 2, SpockIR.Val.int 2]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 1 [SpockIR.Val.int 1, SpockIR.Val.int 1]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 1 [SpockIR.Val.int 1, SpockIR.Val.int 2]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 1 [SpockIR.Val.int 2, SpockIR.Val.int 2]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 1 [SpockIR.Val.int 2, SpockIR.Val.int 1]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 1 [SpockIR.Val.int 1, SpockIR.Val.int 1]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 1 [SpockIR.Val.int 2, SpockIR.Val.int 1]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                 SpockIR.Val.int 1,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 3 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 1,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                 SpockIR.Val.int 1,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                 SpockIR.Val.int 1,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 0 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 1 [SpockIR.Val.int 1, SpockIR.Val.int 2]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                 SpockIR.Val.int 1,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 0 []],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 1 [SpockIR.Val.int 2, SpockIR.Val.int 2]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 1 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 1 [SpockIR.Val.int 1, SpockIR.Val.int 2]],
              SpockIR.Val.struct
                1
                [SpockIR.Val.map
                   [(SpockIR.Val.int 1, SpockIR.Val.ctor 2 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 2 2 [])],
                 SpockIR.Val.int 0,
                 SpockIR.Val.int 2,
                 SpockIR.Val.ctor 0 1 [SpockIR.Val.int 2, SpockIR.Val.int 2]]],
      rep := #[SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 2],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 3 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 4 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 2],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 2],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 3 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 4 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 5 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 2],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 4 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 2],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 4 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 5 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 2],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 5 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 2],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 5 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                  SpockIR.Val.int 1],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 2],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 2],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 2],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 2],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                  SpockIR.Val.int 2],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                  SpockIR.Val.int 2],
               SpockIR.Val.struct
                 5
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                  SpockIR.Val.map
                    [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                  SpockIR.Val.int 2]],
      ini := #[0],
      tgt := #[#[1, 2], #[3, 4], #[4, 5], #[6], #[7, 8], #[9], #[10], #[11], #[12], #[13], #[14, 15], #[15], #[16],
               #[16, 17], #[18, 19], #[19], #[20], #[20, 0], #[21, 22], #[22], #[1], #[23, 24], #[24, 25], #[6],
               #[26, 27], #[9], #[11], #[12]],
      seg := #[#[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 3 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 4 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 3 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 3 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 4 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 4 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 5 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]],
                 [SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 4 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 4 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 4 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 3 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 4 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 4 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 4 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 4 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 5 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 5 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]],
                 [SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 5 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 5 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 4 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 5 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 4 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 5 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 5 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 5 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1]],
                 [SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 5 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]],
                 [SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 5 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 5 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]],
                 [SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]],
                 [SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 0 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]],
                 [SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 0 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 3 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 2 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 3 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 1 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool true), (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                     SpockIR.Val.int 2]]],
               #[[SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 2 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 2],
                  SpockIR.Val.struct
                    5
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.ctor 4 1 []), (SpockIR.Val.int 2, SpockIR.Val.ctor 4 3 [])],
                     SpockIR.Val.map
                       [(SpockIR.Val.int 1, SpockIR.Val.bool false), (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                     SpockIR.Val.int 1]]]],
      wit := #[#[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[]], #[#[], #[]], #[#[]], #[#[]], #[#[]], #[#[]], #[#[]],
               #[#[], #[]], #[#[]], #[#[]], #[#[], #[]], #[#[], #[]], #[#[]], #[#[]], #[#[], #[]], #[#[], #[]], #[#[]],
               #[#[]], #[#[], #[]], #[#[], #[]], #[#[]], #[#[], #[]], #[#[]], #[#[]], #[#[]]],
      q := #[],
      levels := #[],
      depth := 0 }
theorem part_0 : certifySubPartIR prog k file 4 0 = true := by decide +kernel
theorem part_1 : certifySubPartIR prog k file 4 1 = true := by decide +kernel
theorem part_2 : certifySubPartIR prog k file 4 2 = true := by decide +kernel
theorem part_3 : certifySubPartIR prog k file 4 3 = true := by decide +kernel
theorem check : certifyIR prog k file = true :=
  certifyIR_of_subParts (n := 4) (by decide) fun j hj =>
    if h0 : j = 0 then h0 ▸ part_0 else
    if h1 : j = 1 then h1 ▸ part_1 else
    if h2 : j = 2 then h2 ▸ part_2 else
    if h3 : j = 3 then h3 ▸ part_3 else
    absurd hj (by omega)
/-- The refinement, over `Act.Run`, as a kernel-checked theorem. -/
theorem refines : type_of% (certifyIR_sound check) := certifyIR_sound check
/-- The fairness `refines` is about: the strengths (`true` = strong) of the spec's fairness
instances and of the model's helpers. Two empty lists make `refines` a safety theorem. -/
theorem fairness : fairShape prog k = some ([], []) := by decide +kernel
end LockHsPeterson
