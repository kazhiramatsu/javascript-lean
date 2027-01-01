import JPreservationLoopAlways
import JPreservationEquivalence

/-! Source statements with and without continue. The quantified output
    is any typed observation, including an explicit out_div. -/
namespace JsProof.JSCert.Typed.Invariant.Loop
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

theorem no_while_answer (cfg : Input) {st : St} {cx : Ctx}
    (state : StateOK st.val) (context : Context st.val cx.val)
    (jump : Bool) {x : Ext} (code : x.val = repeatStmt jump) (out : Out) :
    ¬Execution.Derives cfg (.stat st cx x out) := by
  have never := (repeating (st := st) (cx := cx) (execution_projects cfg) state context jump).2.2
  exact fun d => never out.val (Runs.adjust d rfl rfl code rfl)

theorem initial_repeats (cfg : Input) (strict jump : Bool) :
    let cx := F.execution_ctx_initial_1 (Branch.bit strict)
    ∃ stmt : Stmt, stmt.val = repeatStmt jump ∧ Source .t_stat stmt.val ∧
      ∀ out, ¬Execution.Derives cfg (.stat F.state_initial_0 cx stmt out) := by
  let cx := F.execution_ctx_initial_1 (Branch.bit strict)
  have hc : Context F.state_initial_0.val cx.val := initial_typed_context (v := strict) rfl
  obtain ⟨source,typed,never⟩ := repeating (st := F.state_initial_0) (cx := cx)
    (execution_projects cfg) initial_typed_state hc jump
  let stmt : Stmt := ⟨repeatStmt jump,typed⟩
  exact ⟨stmt,rfl,source,fun out d => never out.val (Runs.adjust d rfl rfl rfl rfl)⟩

end JsProof.JSCert.Typed.Invariant.Loop
