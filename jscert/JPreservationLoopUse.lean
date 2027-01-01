import JPreservationLoopExample
import JPreservationCatchInitial
import JPreservationEquivalence

/-!
Regressions with a real ES5 store. The labelled loop exits normally
carrying this. In the state-changing example a false test skips both
allocations and a true test propagates the body exception.
-/
namespace JsProof.JSCert.Typed.Invariant.Loop
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

theorem carry_this (cfg : Input) {st : St} {cx : Ctx} {key : E .t_string}
    (state : StateOK st.val) (context : Context st.val cx.val) (name : Name key.val)
    (tail : List Stmt) (source : ∀ item ∈ tail, Source .t_stat item.val) :
    Effect cfg st.val cx.val (labeledLoop key tail) st.val (result "normal" (cx.val.atN 2)) :=
  break_effect (st := st) (cx := cx) (key := key) (execution_projects cfg)
    state context name tail source

theorem stateful (cfg : Input) (b cleanup : Bool) :
    Effect cfg initial Catch.initialCtx.val (literalLoop b (Catch.nested Catch.x cleanup).val)
      (if b then Catch.twice else initial)
      (if b then Catch.thrown cleanup else result "normal" emptyRV) := by
  have bridge := execution_projects cfg
  have body := Catch.trial_effect bridge cleanup
  cases b with
  | false =>
    have h := idle (st := F.state_initial_0) (cx := Catch.initialCtx)
      bridge body.state body.context body.source body.statement
    rw [state_projection] at h
    exact h
  | true =>
    have h := raised (st := F.state_initial_0) (cx := Catch.initialCtx)
      (v := if cleanup then no else loc 21) bridge body
    rw [state_projection] at h
    exact h

end JsProof.JSCert.Typed.Invariant.Loop
