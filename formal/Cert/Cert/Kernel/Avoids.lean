import Cert.SubAction
import Cert.FairShape
/-! Written by `spockcert --lean`: a certificate and its program as Lean terms, checked by
the kernel (`decide +kernel`). The certificate is for refinement 0 of 1 (refines tick_spec::safe via State::as_spec). -/
open SpockIR SpockCert
namespace Avoids
def prog : Program :=
    { tys := #[SpockIR.Ty.bool, SpockIR.Ty.int, SpockIR.Ty.range 0 1, SpockIR.Ty.defn 0, SpockIR.Ty.defn 1],
      types := #[{ name := "State",
                   kind := SpockIR.TypeDefKind.struct
                             [{ name := "b", ty := 0 }, { name := "c", ty := 0 }, { name := "n", ty := 2 }] },
                 { name := "tick_spec::State", kind := SpockIR.TypeDefKind.struct [{ name := "b", ty := 0 }] }],
      consts := #[{ name := "0", ty := 1, locals := [], value := some (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1) },
                  { name := "9", ty := 1, locals := [], value := some (SpockIR.Expr.mk (SpockIR.ExprKind.int 9) 1) }],
      fns := #[{ name := "State::as_spec",
                 params := 1,
                 locals := [{ name := "self", ty := 3 }],
                 ret := 4,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.struct
                             1
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3) 0)
                                0])
                           4,
                 recursive := false },
               { name := "refines tick_spec::safe via State::as_spec",
                 params := 2,
                 locals := [{ name := "self", ty := 3 },
                            { name := "next", ty := 3 },
                            { name := "mapped", ty := 4 },
                            { name := "mapped_next", ty := 4 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3])
                               4)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.let_
                                 3
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 3])
                                   4)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.or)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 4)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 4))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.enabled
                                         8
                                         [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 4,
                                          SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 4])
                                       0))
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "refines tick_spec::safe via State::as_spec (initial states)",
                 params := 1,
                 locals := [{ name := "self", ty := 3 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.enabled
                             9
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.call 0 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3])
                                4])
                           0,
                 recursive := false }],
      actions := #[{ name := "State::init",
                     params := 0,
                     locals := [],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct
                                   0
                                   [SpockIR.Expr.mk (SpockIR.ExprKind.bool false) 0,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.bool false) 0,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1])
                                 3) },
                   { name := "State::toggle",
                     params := 1,
                     locals := [{ name := "self", ty := 3 }],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.update
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3)
                                   [([SpockIR.PathStep.field 0],
                                     SpockIR.Expr.mk
                                       (SpockIR.ExprKind.unary
                                         (SpockIR.UnOp.not)
                                         (SpockIR.Expr.mk
                                           (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3) 0)
                                           0))
                                       0)])
                                 3) },
                   { name := "State::bump",
                     params := 1,
                     locals := [{ name := "self", ty := 3 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.lt)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3) 2)
                                     2)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.int 9) 1))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.update
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3)
                                     [([SpockIR.PathStep.field 2],
                                       SpockIR.Expr.mk
                                         (SpockIR.ExprKind.binary
                                           (SpockIR.BinOp.add)
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3) 2)
                                             2)
                                           (SpockIR.Expr.mk (SpockIR.ExprKind.int 1) 1))
                                         1)])
                                   3))
                               (SpockIR.Step.stop) },
                   { name := "State::reset",
                     params := 1,
                     locals := [{ name := "self", ty := 3 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.eq)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3) 2)
                                     2)
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.int 9) 1))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.update
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3)
                                     [([SpockIR.PathStep.field 2], SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1)])
                                   3))
                               (SpockIR.Step.stop) },
                   { name := "State::next",
                     params := 1,
                     locals := [{ name := "self", ty := 3 },
                                { name := "(step)", ty := 3 },
                                { name := "(step)", ty := 3 },
                                { name := "(step)", ty := 3 }],
                     body := SpockIR.Step.any
                               [SpockIR.Step.bind
                                  1
                                  1
                                  [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3]
                                  (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 3)),
                                SpockIR.Step.bind
                                  2
                                  2
                                  [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3]
                                  (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 3)),
                                SpockIR.Step.bind
                                  3
                                  3
                                  [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3]
                                  (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 3))] },
                   { name := "State::ghost",
                     params := 1,
                     locals := [{ name := "self", ty := 3 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.unary
                                   (SpockIR.UnOp.not)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3) 0)
                                     0))
                                 0)
                               (SpockIR.Step.yield
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.update
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3)
                                     [([SpockIR.PathStep.field 1],
                                       SpockIR.Expr.mk
                                         (SpockIR.ExprKind.unary
                                           (SpockIR.UnOp.not)
                                           (SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 3) 1)
                                             0))
                                         0)])
                                   3))
                               (SpockIR.Step.stop) },
                   { name := "tick_spec::State::init",
                     params := 0,
                     locals := [],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct 1 [SpockIR.Expr.mk (SpockIR.ExprKind.bool false) 0])
                                 4) },
                   { name := "tick_spec::State::tick",
                     params := 1,
                     locals := [{ name := "self", ty := 4 }],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct
                                   1
                                   [SpockIR.Expr.mk
                                      (SpockIR.ExprKind.unary
                                        (SpockIR.UnOp.not)
                                        (SpockIR.Expr.mk
                                          (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 4) 0)
                                          0))
                                      0])
                                 4) },
                   { name := "tick_spec::State::tick (to a state)",
                     params := 2,
                     locals := [{ name := "arg", ty := 4 }, { name := "target", ty := 4 }, { name := "step", ty := 4 }],
                     body := SpockIR.Step.bind
                               2
                               7
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 4]
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 4)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 4))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 4))
                                 (SpockIR.Step.stop)) },
                   { name := "tick_spec::State::init (to a state)",
                     params := 1,
                     locals := [{ name := "target", ty := 4 }, { name := "step", ty := 4 }],
                     body := SpockIR.Step.bind
                               1
                               6
                               []
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 4)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 4))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 4))
                                 (SpockIR.Step.stop)) }],
      state := 0,
      model := { name := "avoids",
                 init := 0,
                 next := 4,
                 hidden := [],
                 log := none,
                 assumptions := [],
                 invariants := [],
                 inductive_ := [],
                 stepProperties := [1],
                 constraints := [],
                 stepConstraints := [],
                 properties := ((Lean.Json.parse "[{\"formula\":{\"State\":[2,[]]},\"locals\":[],\"name\":\"refines tick_spec::safe via State::as_spec: initial states\",\"span\":{\"file\":0,\"hi\":1444,\"lo\":1410}}]").toOption.getD Lean.Json.null),
                 fairness := ((Lean.Json.parse "[{\"action\":5,\"args\":[],\"binders\":[],\"changes\":null,\"locals\":[],\"span\":{\"file\":0,\"hi\":1392,\"lo\":1365},\"strong\":true}]").toOption.getD Lean.Json.null),
                 symmetry := [],
                 view := none,
                 deadlock := false,
                 terminal := none,
                 fair := [{ action := 5, args := [], binders := [], locals := 0, strong := true, changes := none }],
                 refinements := [{ map := 0, init := 6, next := 7, fairness := [] }] } }
def k : Nat := 0
def file : File :=
    { st := #[SpockIR.Val.struct 0 [SpockIR.Val.bool false, SpockIR.Val.bool false, SpockIR.Val.int 0],
              SpockIR.Val.struct 0 [SpockIR.Val.bool true, SpockIR.Val.bool false, SpockIR.Val.int 0],
              SpockIR.Val.struct 0 [SpockIR.Val.bool false, SpockIR.Val.bool false, SpockIR.Val.int 1],
              SpockIR.Val.struct 0 [SpockIR.Val.bool true, SpockIR.Val.bool false, SpockIR.Val.int 1],
              SpockIR.Val.struct 0 [SpockIR.Val.bool false, SpockIR.Val.bool false, SpockIR.Val.int 2],
              SpockIR.Val.struct 0 [SpockIR.Val.bool true, SpockIR.Val.bool false, SpockIR.Val.int 2],
              SpockIR.Val.struct 0 [SpockIR.Val.bool false, SpockIR.Val.bool false, SpockIR.Val.int 3],
              SpockIR.Val.struct 0 [SpockIR.Val.bool true, SpockIR.Val.bool false, SpockIR.Val.int 3],
              SpockIR.Val.struct 0 [SpockIR.Val.bool false, SpockIR.Val.bool false, SpockIR.Val.int 4],
              SpockIR.Val.struct 0 [SpockIR.Val.bool true, SpockIR.Val.bool false, SpockIR.Val.int 4],
              SpockIR.Val.struct 0 [SpockIR.Val.bool false, SpockIR.Val.bool false, SpockIR.Val.int 5],
              SpockIR.Val.struct 0 [SpockIR.Val.bool true, SpockIR.Val.bool false, SpockIR.Val.int 5],
              SpockIR.Val.struct 0 [SpockIR.Val.bool false, SpockIR.Val.bool false, SpockIR.Val.int 6],
              SpockIR.Val.struct 0 [SpockIR.Val.bool true, SpockIR.Val.bool false, SpockIR.Val.int 6],
              SpockIR.Val.struct 0 [SpockIR.Val.bool false, SpockIR.Val.bool false, SpockIR.Val.int 7],
              SpockIR.Val.struct 0 [SpockIR.Val.bool true, SpockIR.Val.bool false, SpockIR.Val.int 7],
              SpockIR.Val.struct 0 [SpockIR.Val.bool false, SpockIR.Val.bool false, SpockIR.Val.int 8],
              SpockIR.Val.struct 0 [SpockIR.Val.bool true, SpockIR.Val.bool false, SpockIR.Val.int 8],
              SpockIR.Val.struct 0 [SpockIR.Val.bool false, SpockIR.Val.bool false, SpockIR.Val.int 9],
              SpockIR.Val.struct 0 [SpockIR.Val.bool true, SpockIR.Val.bool false, SpockIR.Val.int 9]],
      rep := #[SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true],
               SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true],
               SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true],
               SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true],
               SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true],
               SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true],
               SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true],
               SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true],
               SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true],
               SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true]],
      ini := #[0],
      tgt := #[#[1, 2], #[0, 3], #[3, 4], #[2, 5], #[5, 6], #[4, 7], #[7, 8], #[6, 9], #[9, 10], #[8, 11], #[11, 12],
               #[10, 13], #[13, 14], #[12, 15], #[15, 16], #[14, 17], #[17, 18], #[16, 19], #[19, 0], #[18, 1]],
      seg := #[#[[SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool false]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool false]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool true]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool false]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool false]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool true]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool false]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool false]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool true]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool false]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool false]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool true]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool false]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool false]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool true]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool false]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool false]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool true]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool false]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool false]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool true]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool false]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool false]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool true]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool false]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool false]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool true]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool true]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool false], SpockIR.Val.struct 1 [SpockIR.Val.bool false]]],
               #[[SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool false]],
                 [SpockIR.Val.struct 1 [SpockIR.Val.bool true], SpockIR.Val.struct 1 [SpockIR.Val.bool true]]]],
      wit := #[#[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]],
               #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]],
               #[#[], #[]], #[#[], #[]], #[#[], #[]], #[#[], #[]]],
      q := #[],
      levels := #[],
      depth := 0 }
theorem part_0 : certifyPartIR prog k file 3 0 = true := by decide +kernel
theorem part_1 : certifyPartIR prog k file 3 1 = true := by decide +kernel
theorem part_2 : certifyPartIR prog k file 3 2 = true := by decide +kernel
theorem check : certifyIR prog k file = true :=
  certifyIR_of_parts (n := 3) (by decide) fun j hj =>
    if h0 : j = 0 then h0 ▸ part_0 else
    if h1 : j = 1 then h1 ▸ part_1 else
    if h2 : j = 2 then h2 ▸ part_2 else
    absurd hj (by omega)
/-- The refinement, over `Act.Run`, as a kernel-checked theorem. -/
theorem refines : type_of% (certifyIR_sound check) := certifyIR_sound check
/-- The fairness `refines` is about: the strengths (`true` = strong) of the spec's fairness
instances and of the model's helpers. Two empty lists make `refines` a safety theorem. -/
theorem fairness : fairShape prog k = some ([], [true]) := by decide +kernel
end Avoids
