import JPreservationForReview
import JPreservationForBody
import JPreservationBridgeBlocks

/-!
The two reference derivations are kept. In the repaired execution
relation every finite derivation takes the break branch, and that
derivation exists. These statements quantify over all live stores.
-/
namespace JsProof.JSCert.Typed.Invariant.ForLoop.Reference
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

open Switch (Exact direct fields5 fields6)

variable {cfg : Input} {st next : St} {cx : Ctx} {o : Out}
variable {labs : Switch.Labels} {e : Branch.Expr} {p : Stmt} {m : Switch.Saved}
variable {guard change : E (.opt .t_expr)} {r : T}

attribute [local irreducible] JsProof.JSCert.Concrete.op

theorem blocked (hs : StateOK st.val) : ¬Execution.canPropagate (pending st) :=
  must_visit (pending_form hs) (by rw [pending_form hs,(received hs).actual]; rfl)

/-- Blocking terminal bypasses still permits divergence to propagate. -/
theorem divergence {e : Ext} {labels saved cond update body : T}
    (form : e.val = .node "stat_for_5" [labels,saved,cond,atom "out_div",update,body]) :
    Execution.canPropagate e := by
  unfold Execution.canPropagate
  rw [form]
  rintro (tryArm | loopArm)
  · exact (by decide : ("stat_for_5" : String) ≠ "stat_try_1") tryArm.1
  · exact (by decide : ("out_div" : String) ≠ "out_ter") loopArm.2

theorem exit_exact (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Exact cfg st cx body (jumped st) := by
  have eff := Script.Comparison.exit_effect (st := st) (cx := cx) bridge hs hc
  have raw : body.val = Script.Comparison.exit := body_form
  refine ⟨.red_stat_break _ _ _,?_⟩
  intro returned result
  have ok := eff.force (Runs.adjust result rfl rfl raw rfl)
  have observed := (received hs).actual
  rw [record_form] at observed
  exact Subtype.ext (ok.trans observed.symm)

theorem repaired (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Exact cfg st cx statement (consumed st) := by
  have safe := Loop.plain_source.clean
  have val := (regular hs).value.clean hs
  have ok := body_source.clean
  have skip := no_init_clean
  have change : F.resvalue_empty_0.val = Loop.update F.resvalue_empty_0.val record.val := by
    rw [Switch.empty_val,record_form]
    rfl
  apply begin_empty safe skip skip ok
  apply unchecked safe val skip ok
  apply ForLoop.body safe val skip skip ok (exit_exact bridge hs hc)
  apply ForLoop.pending safe val skip skip ok (received hs) change
  exact consume safe skip skip ok ((complete _).clean hs) (regular hs) (target hs)

theorem fixed_and_preserved (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    Derives cfg (.stat st cx statement (jumped st)) ∧
    Derives cfg (.stat st cx statement (consumed st)) ∧
    ¬Execution.Derives cfg (.stat st cx statement (jumped st)) ∧
    Exact cfg st cx statement (consumed st) ∧
    InputOK (.stat st cx statement (consumed st)) ∧
    OutputOK (.stat st cx statement (consumed st)) := by
  have run := repaired bridge hs hc
  have eff := Switch.effect (cmd := statement) source hc run (regular hs)
  have cert := eff.certify rfl rfl rfl run.run
  exact ⟨discarded cfg cx hs,taken cfg cx hs,
    fun other => different hs (run.unique other),run,cert.input,cert.output⟩

end JsProof.JSCert.Typed.Invariant.ForLoop.Reference
