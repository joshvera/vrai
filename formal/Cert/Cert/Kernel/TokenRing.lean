import Cert.SubAction
import Cert.FairShape
/-! Written by `spockcert --lean`: a certificate and its program as Lean terms, checked by
the kernel (`decide +kernel`). The certificate is for refinement 0 of 1 (refines ring_spec::main via State::as_spec). -/
open SpockIR SpockCert
namespace TokenRing
def prog : Program :=
    { tys := #[SpockIR.Ty.bool, SpockIR.Ty.int, SpockIR.Ty.range 2 3, SpockIR.Ty.defn 0, SpockIR.Ty.tuple [2, 3],
               SpockIR.Ty.set 4, SpockIR.Ty.seq 4, SpockIR.Ty.map 2 0, SpockIR.Ty.defn 4, SpockIR.Ty.range 2 4,
               SpockIR.Ty.map 9 0, SpockIR.Ty.defn 2, SpockIR.Ty.defn 1, SpockIR.Ty.tuple [11, 12],
               SpockIR.Ty.tuple [11, 4], SpockIR.Ty.defn 3, SpockIR.Ty.tuple [15, 12], SpockIR.Ty.tuple [15, 4],
               SpockIR.Ty.tuple [8, 12], SpockIR.Ty.tuple [8, 4], SpockIR.Ty.defn 5, SpockIR.Ty.defn 6],
      types := #[{ name := "Msg", kind := SpockIR.TypeDefKind.variant [{ name := "Token", fields := [] }] },
                 { name := "Sent",
                   kind := SpockIR.TypeDefKind.variant
                             [{ name := "Delivered", fields := [] }, { name := "Lost", fields := [] }] },
                 { name := "Bag", kind := SpockIR.TypeDefKind.struct [{ name := "flight", ty := 5 }] },
                 { name := "Fifo", kind := SpockIR.TypeDefKind.struct [{ name := "queue", ty := 6 }] },
                 { name := "Lossy", kind := SpockIR.TypeDefKind.struct [{ name := "flight", ty := 5 }] },
                 { name := "State",
                   kind := SpockIR.TypeDefKind.struct [{ name := "has", ty := 7 }, { name := "net", ty := 8 }] },
                 { name := "ring_spec::State", kind := SpockIR.TypeDefKind.struct [{ name := "has", ty := 10 }] }],
      consts := #[{ name := "N", ty := 1, locals := [], value := some (SpockIR.Expr.mk (SpockIR.ExprKind.int 3) 1) },
                  { name := "ring_spec::N",
                    ty := 1,
                    locals := [],
                    value := some (SpockIR.Expr.mk (SpockIR.ExprKind.const 0) 1) },
                  { name := "0", ty := 1, locals := [], value := some (SpockIR.Expr.mk (SpockIR.ExprKind.int 0) 1) },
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
                                        (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20) 0)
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
                 recursive := false },
               { name := "refines ring_spec::main via State::as_spec",
                 params := 2,
                 locals := [{ name := "self", ty := 20 },
                            { name := "next", ty := 20 },
                            { name := "mapped", ty := 21 },
                            { name := "mapped_next", ty := 21 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 1 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20])
                               21)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.let_
                                 3
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call 1 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 20])
                                   21)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.or)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 21)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 21))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.enabled
                                         17
                                         [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 21,
                                          SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 21])
                                       0))
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "refines ring_spec::main via State::as_spec (initial states)",
                 params := 1,
                 locals := [{ name := "self", ty := 20 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.enabled
                             18
                             [SpockIR.Expr.mk
                                (SpockIR.ExprKind.call 1 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20])
                                21])
                           0,
                 recursive := false },
               { name := "refines ring_spec::main via State::as_spec (weakly_fair ring_spec::State::arrive, disabled)",
                 params := 1,
                 locals := [{ name := "self", ty := 20 }, { name := "mapped", ty := 21 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             1
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 1 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20])
                               21)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.unary
                                 (SpockIR.UnOp.not)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.enabled 19 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 21])
                                   0))
                               0))
                           0,
                 recursive := false },
               { name := "refines ring_spec::main via State::as_spec (weakly_fair ring_spec::State::arrive, taken)",
                 params := 2,
                 locals := [{ name := "self", ty := 20 },
                            { name := "next", ty := 20 },
                            { name := "mapped", ty := 21 },
                            { name := "mapped_next", ty := 21 }],
                 ret := 0,
                 body := SpockIR.Expr.mk
                           (SpockIR.ExprKind.let_
                             2
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.call 1 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20])
                               21)
                             (SpockIR.Expr.mk
                               (SpockIR.ExprKind.let_
                                 3
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.call 1 [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 20])
                                   21)
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.enabled
                                     20
                                     [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 21,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 21])
                                   0))
                               0))
                           0,
                 recursive := false }],
      actions := #[{ name := "Bag::new",
                     params := 0,
                     locals := [],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct 2 [SpockIR.Expr.mk (SpockIR.ExprKind.set []) 5])
                                 11) },
                   { name := "Bag::send",
                     params := 3,
                     locals := [{ name := "self", ty := 11 }, { name := "to", ty := 2 }, { name := "m", ty := 3 }],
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
                                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11)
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
                                      11,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.ctor 1 0 []) 12])
                                 13) },
                   { name := "Bag::recv",
                     params := 1,
                     locals := [{ name := "self", ty := 11 }, { name := "p", ty := 4 }],
                     body := SpockIR.Step.oneOf
                               1
                               (SpockIR.Domain.set
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11) 0)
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
                                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 11)
                                                   0)
                                                 5)
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.set [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 4])
                                                 5))
                                             5])
                                        11,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 4])
                                   14)) },
                   { name := "Fifo::new",
                     params := 0,
                     locals := [],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct 3 [SpockIR.Expr.mk (SpockIR.ExprKind.seq []) 6])
                                 15) },
                   { name := "Fifo::send",
                     params := 3,
                     locals := [{ name := "self", ty := 15 }, { name := "to", ty := 2 }, { name := "m", ty := 3 }],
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
                                                  (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15)
                                                  0)
                                                6,
                                              SpockIR.Expr.mk
                                                (SpockIR.ExprKind.tuple
                                                  [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 2,
                                                   SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 3])
                                                4])
                                           6])
                                      15,
                                    SpockIR.Expr.mk (SpockIR.ExprKind.ctor 1 0 []) 12])
                                 16) },
                   { name := "Fifo::recv",
                     params := 1,
                     locals := [{ name := "self", ty := 15 }],
                     body := SpockIR.Step.ite
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.binary
                                   (SpockIR.BinOp.gt)
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.builtin
                                       (SpockIR.Builtin.len)
                                       [SpockIR.Expr.mk
                                          (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15) 0)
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
                                                    (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15)
                                                    0)
                                                  6])
                                             6])
                                        15,
                                      SpockIR.Expr.mk
                                        (SpockIR.ExprKind.builtin
                                          (SpockIR.Builtin.head)
                                          [SpockIR.Expr.mk
                                             (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 15) 0)
                                             6])
                                        4])
                                   17))
                               (SpockIR.Step.stop) },
                   { name := "Lossy::new",
                     params := 0,
                     locals := [],
                     body := SpockIR.Step.yield
                               (SpockIR.Expr.mk
                                 (SpockIR.ExprKind.struct 4 [SpockIR.Expr.mk (SpockIR.ExprKind.set []) 5])
                                 8) },
                   { name := "Lossy::send",
                     params := 3,
                     locals := [{ name := "self", ty := 8 }, { name := "to", ty := 2 }, { name := "m", ty := 3 }],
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
                                       SpockIR.Expr.mk (SpockIR.ExprKind.ctor 1 0 []) 12])
                                    18),
                                SpockIR.Step.yield
                                  (SpockIR.Expr.mk
                                    (SpockIR.ExprKind.tuple
                                      [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8,
                                       SpockIR.Expr.mk (SpockIR.ExprKind.ctor 1 1 []) 12])
                                    18)] },
                   { name := "Lossy::recv",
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
                                          4
                                          [SpockIR.Expr.mk
                                             (SpockIR.ExprKind.binary
                                               (SpockIR.BinOp.diff)
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.field
                                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 8)
                                                   0)
                                                 5)
                                               (SpockIR.Expr.mk
                                                 (SpockIR.ExprKind.set [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 4])
                                                 5))
                                             5])
                                        8,
                                      SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 4])
                                   19)) },
                   { name := "State::init",
                     params := 0,
                     locals := [{ name := "net", ty := 8 }, { name := "n", ty := 2 }],
                     body := SpockIR.Step.bind
                               0
                               6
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
                                { name := "(step)", ty := 18 },
                                { name := "(tuple)", ty := 18 },
                                { name := "net", ty := 8 },
                                { name := "sent", ty := 12 }],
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
                                 7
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
                                   (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 18)
                                   (SpockIR.Step.let_
                                     4
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.component (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 18) 0)
                                       8)
                                     (SpockIR.Step.let_
                                       5
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.component (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 18) 1)
                                         12)
                                       (SpockIR.Step.match_
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 5) 12)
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
                                { name := "(step)", ty := 19 },
                                { name := "(tuple)", ty := 19 },
                                { name := "net", ty := 8 },
                                { name := "(tuple)", ty := 4 },
                                { name := "to", ty := 2 },
                                { name := "m", ty := 3 }],
                     body := SpockIR.Step.bind
                               1
                               8
                               [SpockIR.Expr.mk
                                  (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 20) 1)
                                  8]
                               (SpockIR.Step.let_
                                 2
                                 (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 19)
                                 (SpockIR.Step.let_
                                   3
                                   (SpockIR.Expr.mk
                                     (SpockIR.ExprKind.component (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 19) 0)
                                     8)
                                   (SpockIR.Step.let_
                                     4
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.component (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 19) 1)
                                       4)
                                     (SpockIR.Step.let_
                                       5
                                       (SpockIR.Expr.mk
                                         (SpockIR.ExprKind.component (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 4) 4) 0)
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
                                            (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21) 0)
                                            10)
                                          [([SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 9)],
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
                                             (SpockIR.ExprKind.field (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21) 0)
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
                                            [([SpockIR.PathStep.index (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 9)],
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
                                  (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 3) 21))] },
                   { name := "ring_spec::State::next (to a state)",
                     params := 2,
                     locals := [{ name := "arg", ty := 21 },
                                { name := "target", ty := 21 },
                                { name := "step", ty := 21 }],
                     body := SpockIR.Step.bind
                               2
                               16
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21]
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 21)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 21))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 21))
                                 (SpockIR.Step.stop)) },
                   { name := "ring_spec::State::init (to a state)",
                     params := 1,
                     locals := [{ name := "target", ty := 21 }, { name := "step", ty := 21 }],
                     body := SpockIR.Step.bind
                               1
                               13
                               []
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.eq)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 21)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 21))
                                 (SpockIR.Step.stop)) },
                   { name := "ring_spec::State::arrive (a change)",
                     params := 1,
                     locals := [{ name := "arg", ty := 21 }, { name := "step", ty := 21 }],
                     body := SpockIR.Step.bind
                               1
                               15
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21]
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.ne)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21)
                                     (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 21))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 21))
                                 (SpockIR.Step.stop)) },
                   { name := "ring_spec::State::arrive (to a state)",
                     params := 2,
                     locals := [{ name := "arg", ty := 21 },
                                { name := "target", ty := 21 },
                                { name := "step", ty := 21 }],
                     body := SpockIR.Step.bind
                               2
                               15
                               [SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21]
                               (SpockIR.Step.ite
                                 (SpockIR.Expr.mk
                                   (SpockIR.ExprKind.binary
                                     (SpockIR.BinOp.and)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.eq)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 21)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 1) 21))
                                       0)
                                     (SpockIR.Expr.mk
                                       (SpockIR.ExprKind.binary
                                         (SpockIR.BinOp.ne)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 0) 21)
                                         (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 21))
                                       0))
                                   0)
                                 (SpockIR.Step.yield (SpockIR.Expr.mk (SpockIR.ExprKind.local_ 2) 21))
                                 (SpockIR.Step.stop)) }],
      state := 5,
      model := { name := "live",
                 init := 9,
                 next := 12,
                 hidden := [],
                 log := none,
                 assumptions := [],
                 invariants := [2],
                 inductive_ := [],
                 stepProperties := [3],
                 constraints := [],
                 stepConstraints := [],
                 properties := ((Lean.Json.parse "[{\"formula\":{\"State\":[4,[]]},\"locals\":[],\"name\":\"refines ring_spec::main via State::as_spec: initial states\",\"span\":{\"file\":0,\"hi\":3851,\"lo\":3817}},{\"formula\":{\"Or\":[{\"Always\":{\"Eventually\":{\"State\":[5,[]]}}},{\"Always\":{\"Eventually\":{\"Step\":[6,[]]}}}]},\"locals\":[],\"name\":\"refines ring_spec::main via State::as_spec: fairness\",\"span\":{\"file\":0,\"hi\":3851,\"lo\":3817}}]").toOption.getD Lean.Json.null),
                 fairness := ((Lean.Json.parse "[{\"action\":11,\"args\":[],\"binders\":[],\"changes\":null,\"locals\":[],\"span\":{\"file\":0,\"hi\":3799,\"lo\":3772},\"strong\":false}]").toOption.getD Lean.Json.null),
                 symmetry := [],
                 view := none,
                 deadlock := true,
                 terminal := none,
                 fair := [{ action := 11, args := [], binders := [], locals := 0, strong := false, changes := none }],
                 refinements := [{ map := 1,
                                   init := 13,
                                   next := 16,
                                   fairness := [{ action := 15,
                                                  args := [],
                                                  binders := [],
                                                  locals := 0,
                                                  strong := false,
                                                  changes := none }] }] } }
def k : Nat := 0
def file : File :=
    { st := #[SpockIR.Val.struct
                5
                [SpockIR.Val.map
                   [(SpockIR.Val.int 0, SpockIR.Val.bool true),
                    (SpockIR.Val.int 1, SpockIR.Val.bool false),
                    (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.struct 4 [SpockIR.Val.set []]],
              SpockIR.Val.struct
                5
                [SpockIR.Val.map
                   [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                    (SpockIR.Val.int 1, SpockIR.Val.bool false),
                    (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.struct
                   4
                   [SpockIR.Val.set [SpockIR.Val.tuple [SpockIR.Val.int 1, SpockIR.Val.ctor 0 0 []]]]],
              SpockIR.Val.struct
                5
                [SpockIR.Val.map
                   [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                    (SpockIR.Val.int 1, SpockIR.Val.bool true),
                    (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.struct 4 [SpockIR.Val.set []]],
              SpockIR.Val.struct
                5
                [SpockIR.Val.map
                   [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                    (SpockIR.Val.int 1, SpockIR.Val.bool false),
                    (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.struct
                   4
                   [SpockIR.Val.set [SpockIR.Val.tuple [SpockIR.Val.int 2, SpockIR.Val.ctor 0 0 []]]]],
              SpockIR.Val.struct
                5
                [SpockIR.Val.map
                   [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                    (SpockIR.Val.int 1, SpockIR.Val.bool false),
                    (SpockIR.Val.int 2, SpockIR.Val.bool true)],
                 SpockIR.Val.struct 4 [SpockIR.Val.set []]],
              SpockIR.Val.struct
                5
                [SpockIR.Val.map
                   [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                    (SpockIR.Val.int 1, SpockIR.Val.bool false),
                    (SpockIR.Val.int 2, SpockIR.Val.bool false)],
                 SpockIR.Val.struct
                   4
                   [SpockIR.Val.set [SpockIR.Val.tuple [SpockIR.Val.int 0, SpockIR.Val.ctor 0 0 []]]]]],
      rep := #[SpockIR.Val.struct
                 6
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 0, SpockIR.Val.bool true),
                     (SpockIR.Val.int 1, SpockIR.Val.bool false),
                     (SpockIR.Val.int 2, SpockIR.Val.bool false)]],
               SpockIR.Val.struct
                 6
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                     (SpockIR.Val.int 1, SpockIR.Val.bool false),
                     (SpockIR.Val.int 2, SpockIR.Val.bool false)]],
               SpockIR.Val.struct
                 6
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                     (SpockIR.Val.int 1, SpockIR.Val.bool true),
                     (SpockIR.Val.int 2, SpockIR.Val.bool false)]],
               SpockIR.Val.struct
                 6
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                     (SpockIR.Val.int 1, SpockIR.Val.bool false),
                     (SpockIR.Val.int 2, SpockIR.Val.bool false)]],
               SpockIR.Val.struct
                 6
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                     (SpockIR.Val.int 1, SpockIR.Val.bool false),
                     (SpockIR.Val.int 2, SpockIR.Val.bool true)]],
               SpockIR.Val.struct
                 6
                 [SpockIR.Val.map
                    [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                     (SpockIR.Val.int 1, SpockIR.Val.bool false),
                     (SpockIR.Val.int 2, SpockIR.Val.bool false)]]],
      ini := #[0],
      tgt := #[#[1], #[2], #[3], #[4], #[5], #[0]],
      seg := #[#[[SpockIR.Val.struct
                    6
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 0, SpockIR.Val.bool true),
                        (SpockIR.Val.int 1, SpockIR.Val.bool false),
                        (SpockIR.Val.int 2, SpockIR.Val.bool false)]],
                  SpockIR.Val.struct
                    6
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                        (SpockIR.Val.int 1, SpockIR.Val.bool false),
                        (SpockIR.Val.int 2, SpockIR.Val.bool false)]]]],
               #[[SpockIR.Val.struct
                    6
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                        (SpockIR.Val.int 1, SpockIR.Val.bool false),
                        (SpockIR.Val.int 2, SpockIR.Val.bool false)]],
                  SpockIR.Val.struct
                    6
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                        (SpockIR.Val.int 1, SpockIR.Val.bool true),
                        (SpockIR.Val.int 2, SpockIR.Val.bool false)]]]],
               #[[SpockIR.Val.struct
                    6
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                        (SpockIR.Val.int 1, SpockIR.Val.bool true),
                        (SpockIR.Val.int 2, SpockIR.Val.bool false)]],
                  SpockIR.Val.struct
                    6
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                        (SpockIR.Val.int 1, SpockIR.Val.bool false),
                        (SpockIR.Val.int 2, SpockIR.Val.bool false)]]]],
               #[[SpockIR.Val.struct
                    6
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                        (SpockIR.Val.int 1, SpockIR.Val.bool false),
                        (SpockIR.Val.int 2, SpockIR.Val.bool false)]],
                  SpockIR.Val.struct
                    6
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                        (SpockIR.Val.int 1, SpockIR.Val.bool false),
                        (SpockIR.Val.int 2, SpockIR.Val.bool true)]]]],
               #[[SpockIR.Val.struct
                    6
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                        (SpockIR.Val.int 1, SpockIR.Val.bool false),
                        (SpockIR.Val.int 2, SpockIR.Val.bool true)]],
                  SpockIR.Val.struct
                    6
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                        (SpockIR.Val.int 1, SpockIR.Val.bool false),
                        (SpockIR.Val.int 2, SpockIR.Val.bool false)]]]],
               #[[SpockIR.Val.struct
                    6
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 0, SpockIR.Val.bool false),
                        (SpockIR.Val.int 1, SpockIR.Val.bool false),
                        (SpockIR.Val.int 2, SpockIR.Val.bool false)]],
                  SpockIR.Val.struct
                    6
                    [SpockIR.Val.map
                       [(SpockIR.Val.int 0, SpockIR.Val.bool true),
                        (SpockIR.Val.int 1, SpockIR.Val.bool false),
                        (SpockIR.Val.int 2, SpockIR.Val.bool false)]]]]],
      wit := #[#[#[0]], #[#[0]], #[#[0]], #[#[0]], #[#[0]], #[#[0]]],
      q := #[#[false, true, false, true, false, true]],
      levels := #[#[[], [(0, some 0)], [], [(1, some 0)], [], [(2, some 0)]]],
      depth := 1 }
theorem check : certifyIR prog k file = true := by decide +kernel
/-- The refinement, over `Act.Run`, as a kernel-checked theorem. -/
theorem refines : type_of% (certifyIR_sound check) := certifyIR_sound check
/-- The fairness `refines` is about: the strengths (`true` = strong) of the spec's fairness
instances and of the model's helpers. Two empty lists make `refines` a safety theorem. -/
theorem fairness : fairShape prog k = some ([false], [false]) := by decide +kernel
end TokenRing
