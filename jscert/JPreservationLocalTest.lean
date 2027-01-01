import JPreservationLocalEvaluate

/-!
ToBoolean follows GetValue in its *post* state. The older atom lemma
assumes no mutation, so only the conversion part of its proof is used.
These statements give the same test interface to while, for and if.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post : St} {p : E .t_expr} {req : E (.request .t_value)} {r : Branch.Receipt}

theorem return_boolean {b : Bool} (state : StateOK post.val)
    (step : Execution.Derives cfg (.spec st cx req r))
    (code : req.val = .node "spec_expr_get_value_conv_2" [normalOut post.val (flag b)]) :
    r.val = answer post.val (flag b) := by
  cases WithStmt.at_spec_expr_get_value_conv_2 step code
      (quiet_normal rfl state (.value (.primitive (.boolean b)))) with
  | red_spec_expr_get_value_conv_2 _ next _ val =>
    obtain ⟨same,input⟩ := received (a := val) (st := next) state
      (.primitive (.boolean b)) (singleton (unwrap r728 code).2)
    change op {} "vret" [next.val,val.val] = _
    rw [same,input]
    exact Branch.return_flag state _

theorem Evaluation.convert (h : Evaluation cfg st cx x post v)
    (bridge : Projects (Execution.Derives cfg))
    (step : Execution.Derives cfg (.spec st cx req r))
    (code : req.val = .node "spec_expr_get_value_conv_1" [Branch.conversion,answer post.val v]) :
    r.val = answer post.val (flag (Branch.truth v)) := by
  cases WithStmt.at_spec_expr_get_value_conv_1 step code (quiet rfl) with
  | red_spec_expr_get_value_conv_1 _ next _ fn val output _ toBoolean tail =>
    obtain ⟨call,read⟩ := pair_args (unwrap r727 code).2
    obtain ⟨state,input⟩ := read_answer read
    rw [show next = post from Subtype.ext state] at toBoolean
    have check : Branch.Check post.val cx.val (F.alt0 fn val).val output.val :=
      Branch.verified (bridge.trace toBoolean)
    have converted := check h.final (h.context.later h.frame) (.base h.result) (by
      change op {} "apply" [fn.val,val.val] = _
      rw [call,input]
      exact Branch.invoke h.result)
    apply return_boolean h.final tail
    change op {} _ [output.val] = _
    rw [converted]
    exact node_eq r728 (single_ok (normal_ok h.final (.primitive (.boolean _))))

theorem Evaluation.test_only (h : Evaluation cfg st cx x post v)
    (bridge : Projects (Execution.Derives cfg))
    (step : Execution.Derives cfg (.spec st cx req r))
    (code : req.val = Branch.request x) : r.val = answer post.val (flag (Branch.truth v)) := by
  cases WithStmt.at_spec_expr_get_value_conv step code (quiet rfl) with
  | red_spec_expr_get_value_conv _ _ expr fn _ value first tail =>
    obtain ⟨call,input⟩ := pair_args (unwrap r726 code).2
    have result := h.force first input
    apply h.convert bridge tail
    change op {} _ [fn.val,value.val] = _
    rw [call,result]
    exact node_eq r727 (both_ok Branch.conversion_clean
      (answer_ok h.final (by rw [Value_asVal h.result]; exact h.result)))

theorem Evaluation.test (h : Evaluation cfg st cx x post v)
    (bridge : Projects (Execution.Derives cfg)) :
    Branch.Test cfg st.val cx.val x post.val (Branch.truth v) := by
  refine ⟨h.state,h.context,st.property,cx.property,h.source,h.typed,
    h.final,post.property,h.frame,?_⟩
  intro s c p r es ec ex
  rw [show s = st from Subtype.ext es,show c = cx from Subtype.ext ec,
    show p = h.expr from Subtype.ext ex]
  constructor
  · intro d
    exact h.test_only bridge d (Branch.request_eq h.source)
  · intro reply
    have same : r = Branch.receipt post (Branch.truth h.data.val) :=
      Subtype.ext (reply.trans (Branch.receipt_eq h.final _).symm)
    rw [same]
    exact .red_spec_expr_get_value_conv _ _ _ _ _ _ h.run
      ((Branch.continue_pair (w := h.data) h.result).execution cfg)

end JsProof.JSCert.Typed.Invariant.Local
