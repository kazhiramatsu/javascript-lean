import JPreservationNumericRead

/-!
Construction and inversion for a numeric compound assignment, followed by
GetValue. This conclusion includes the post-state, not only the number.
-/
namespace JsProof.JSCert.Typed.Invariant.Numeric
open Concrete Total Total.Heap Window Control Values
open Script.Global (Expression quiet quiet_normal)
open Local (Response Query)
open JsProof.JSCert.Source
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
  {s t l v w a b c : T} {x y z : Number}

open Local (Evaluation Target Write)
open Catch (quad four_ok)
variable {start mid post : St} {k : Opcode}

variable {entry : St}

def compound (l : T) (k : Opcode) (w : T) :=
  T.node "expr_assign" [l,present k.raw,w]

theorem compound_source (left : Source .t_expr l) (right : Source .t_expr w) :
    Source .t_expr (compound l k w) :=
  .node rfl (.group10 .expr_assign_3) r215 (.args left
    (.args (.some k.source) (.args right .noArgs)))

theorem compound_eq {lhs rhs : E .t_expr} (good : lhs.val.ok = true) (valid : rhs.val.ok = true) :
    (F.expr_assign_3 lhs (F.Some_1 k.term) rhs).val = compound lhs.val k rhs.val := by
  change op {} _ [lhs.val,op {} "Some" [k.raw],rhs.val] = _
  rw [node_eq (k := "Some") (xs := [k.raw]) r70 (single_ok k.source.clean)]
  exact node_eq r215 (three_ok good (Source.clean (.some k.source)) valid)

theorem Loaded.respond (h : Loaded cfg start cx l entry a st x)
    (rhs : Evaluation cfg st cx w mid (num y))
    (computed : Response cfg mid cx (binary k x y) (normalOut mid.val (num z)))
    (put : Write cfg mid cx a (num z) post) :
    Response cfg start cx (compound l k w) (normalOut post.val (num z)) := by
  have normal : Normal entry.val a := .reference h.left.reference
  constructor
  · let lhs : E .t_expr := ⟨l,h.left.typed⟩
    let slot : E .t_resvalue := ⟨a,normal.typed h.state⟩
    have read : Execution.Derives cfg (.spec entry cx (F.spec_get_value_1 slot)
        (F.ret_2 st (value x))) :=
      (h.read.iff (p := F.spec_get_value_1 slot)
        (node_eq r762 (single_ok (normal.clean h.state)))).mpr
        (ret_value rhs.state (.primitive (.number x)))
    exact ⟨F.expr_assign_3 lhs (F.Some_1 k.term) rhs.expr,F.out_ter_2 post (value z),
      compound_eq (lhs := lhs) (rhs := rhs.expr) h.left.source.clean rhs.source.clean,
      value_out (w := value z) put.final put.stored,
      .red_expr_assign _ _ _ _ _ _ (F.out_ter_2 entry slot)
        ((h.left.response.iff (e := lhs) rfl).mpr (emit_normal h.state normal))
        (.red_expr_assign_1_compound _ _ _ _ _ _ _ _ read
          (.red_expr_assign_2_compound_get_value _ _ _ _ _ _ _ _ _ rhs.run
            (.red_expr_assign_3_compound_op _ _ _ _ _ _ _ (F.out_ter_2 mid (value z)) _
              ((computed.iff (binary_eq k x y)).mpr (value_out (w := value z) put.state put.value))
              (.red_expr_assign_3' _ _ _ _ _ _ (put.run (a := slot) (w := value z) rfl rfl)))))⟩
  · intro term output run code
    cases Local.at_expr_assign run code (quiet rfl) with
    | red_expr_assign _ _ opt _ expr _ lhs seen done =>
      obtain ⟨target,opEq,input⟩ := triple (unwrap r215 code).2
      have read := h.left.response.force seen target
      apply h.tail rhs computed put done
      change op {} _ [lhs.val,opt.val,expr.val] = _
      rw [read,opEq,input]
      exact node_eq r216 (three_ok (Outcome.clean (.terminated h.state (.normal normal)))
        (Source.clean (.some k.source)) rhs.source.clean)

theorem Loaded.assign (h : Loaded cfg start cx l entry a st x)
    (rhs : Evaluation cfg st cx w mid (num y))
    (computed : Response cfg mid cx (binary k x y) (normalOut mid.val (num z)))
    (put : Write cfg mid cx a (num z) post)
    (bridge : Projects (Execution.Derives cfg)) :
    Evaluation cfg start cx (compound l k w) post (num z) := by
  have source := compound_source (k := k) h.left.source rhs.source
  have typed : Has .t_expr (compound l k w) := by
    have eq := compound_eq (k := k) (lhs := ⟨l,h.left.typed⟩) (rhs := rhs.expr)
      h.left.source.clean rhs.source.clean
    exact eq ▸ (F.expr_assign_3 ⟨l,h.left.typed⟩ (F.Some_1 k.term) rhs.expr).property
  have frame := ((h.left.frame.trans h.frame).trans rhs.frame).trans put.frame
  exact ⟨h.left.state,h.left.context,source,typed,put.final,frame,put.stored,
    (h.respond rhs computed put).fetch source typed put.final (.value put.stored)
      (Local.pure_read put.final (h.left.context.later frame) bridge put.stored)⟩

theorem Loaded.numeric {b : Objects.Compound.Binary}
    (h : Loaded cfg start cx l entry a st x)
    (rhs : Evaluation cfg st cx w mid (num y)) (opCode : MathCode k b)
    (equation : Test262.Compound.ArithmeticNumber.run x y b = some z)
    (put : Write cfg mid cx a (num z) post)
    (bridge : Projects (Execution.Derives cfg)) :
    Evaluation cfg start cx (compound l k w) post (num z) :=
  h.assign rhs (opCode.evaluate rhs.final equation) put bridge

end JsProof.JSCert.Typed.Invariant.Numeric
