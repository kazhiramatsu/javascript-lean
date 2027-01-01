import JPreservationOverride
import JPreservationEquivalence
import JCounterExamples

/-! End-to-end control laws using the complete statement projection. -/
namespace JsProof.JSCert.Typed.Invariant.Control
open Concrete Total Window
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

theorem Effect.of_segment (cfg : Input) {s : St} {c : Ctx} {p : Stmt} {t r : T}
    (hs : StateOK s.val) (hc : Context s.val c.val) (src : Source .t_stat p.val)
    (pred : Segment s.val c.val .t_ext_stat p.val t r) (typed : Has .t_state t) :
    Effect cfg s.val c.val p.val t r :=
  segment (execution_projects cfg) hs hc src pred typed

theorem finally_exact (cfg : Input) {s : St} {c : Ctx} (o : Out)
    (hs : StateOK s.val) (hc : Context s.val c.val) :
    Execution.Derives cfg (.stat s c ReferenceTry.program o) ↔ o = ReferenceTry.out s false :=
  overrides_only (execution_projects cfg) hs hc o

theorem initial_repair (cfg : Input) :
    let s := F.state_initial_0
    let c := ReferenceCases.initCtx
    let previous := Judgment.stat s c ReferenceTry.program (ReferenceTry.out s true)
    let corrected := Judgment.stat s c ReferenceTry.program (ReferenceTry.out s false)
    Derives cfg previous ∧ ¬ Execution.Derives cfg previous ∧
      Execution.Derives cfg corrected ∧ InputOK corrected ∧ OutputOK corrected := by
  have hc : Context F.state_initial_0.val ReferenceCases.initCtx.val :=
    initial_typed_context (v := false) (b := F.false_0) rfl
  obtain ⟨old,blocked,run⟩ := strict_repair (execution_projects cfg) initial_typed_state hc
  have eff := overriding (execution_projects cfg) initial_typed_state hc
  have safe := eff.certify rfl rfl rfl run
  exact ⟨old,blocked,run,safe.input,safe.output⟩

end JsProof.JSCert.Typed.Invariant.Control
