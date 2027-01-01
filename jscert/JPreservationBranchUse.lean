import JPreservationBranchExample
import JPreservationCatchInitial
import JPreservationEquivalence

/-!
The positive arm performs two shadowing allocations in nested handlers.
The implicit negative arm leaves the original store untouched. The same
statement may also supply an explicit alternative with a distinct exit.
-/
namespace JsProof.JSCert.Typed.Invariant.Branch
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

theorem condition (cfg : Input) {st : St} {cx : Ctx} {e v : T}
    (state : StateOK st.val) (context : Context st.val cx.val)
    (atom : Atom cx.val e v) (safe : UniqueRaw v) :
    Test cfg st.val cx.val e st.val (truth v) :=
  atomic atom safe state context (execution_projects cfg)

theorem guarded_shadow (cfg : Input) (b cleanup : Bool) :
    Effect cfg initial Catch.initialCtx.val (gate b (Catch.nested Catch.x cleanup)).val
      (if b then Catch.twice else initial)
      (if b then Catch.thrown cleanup else result "normal" emptyRV) := by
  have project := execution_projects cfg
  have entered := Catch.trial_effect project cleanup
  have h := gate_effect (s := F.state_initial_0) (c := Catch.initialCtx)
    (p := Catch.nested Catch.x cleanup) project entered b
  rwa [state_projection] at h

theorem two_exits (cfg : Input) (b cleanup : Bool) (o : Out) :
    Execution.Derives cfg (.stat F.state_initial_0 Catch.initialCtx
      (chooseArm b (Catch.nested Catch.x cleanup) (ReferenceTry.statement true)) o) ↔
      o.val = done (if b then Catch.twice else initial)
        (if b then Catch.thrown cleanup else result "throw" (flag true)) := by
  have project := execution_projects cfg
  have entered := Catch.trial_effect project cleanup
  have fallback := bool_throw (s := F.state_initial_0) (c := Catch.initialCtx)
    project entered.state entered.context true
  have h := choose_effect (s := F.state_initial_0) (c := Catch.initialCtx)
    (p := Catch.nested Catch.x cleanup) (q := ReferenceTry.statement true)
    project entered fallback b
  rw [Effect.iff_derives (s := F.state_initial_0) (c := Catch.initialCtx)
    (p := chooseArm b (Catch.nested Catch.x cleanup) (ReferenceTry.statement true)) h o]
  rw [state_projection]

end JsProof.JSCert.Typed.Invariant.Branch
