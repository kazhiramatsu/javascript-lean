import JFlowLogicalWrites

/-!
An expression in statement position may make calls even when
its value is subsequently ignored. Only a normal result reaches the tail.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.ExpressionStmt
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers Condition
variable {m : Module} {keys : List String} {rights : Bindings.Rights} {ss : List Stmt}
  {e : Flow.Expr} {s : World} {v : Val} {sys : Machine}

theorem normal (run : Runs sys (eval m e) s (.ok v) s) :
    Runs sys (exec m (.expr e)) s (.ok ()) s := by
  rw [exec,Act.discard]
  exact run.thenDo .done

def discard (arg : Test m keys e) (tail : Blocks.Program m keys ss rights) :
    Blocks.Program m keys (.expr e :: ss) rights where
  compute f := Branches.discarded (arg.compute f) (tail.compute f)
  needs cs h f := arg.needs cs h f ∧ after (arg.compute f) (fun _ => tail.needs cs h f)
  covered := by
    intro cs gate h input
    exact ⟨arg.covered gate _ _,after_iff.mpr (fun _ _ => tail.covered gate _ _)⟩
  runs := by
    intro cs s f gate scope
    have first := arg.runs gate.1 scope.base
    cases hit : arg.compute f with
    | error err =>
      rw [hit] at first
      refine ⟨s,Runs.abrupt ?_,rfl,rfl⟩
      rw [exec,Act.discard]
      exact Application.stop first
    | ok v =>
      rw [hit] at first
      obtain ⟨t,later,apart⟩ := tail.runs (after_iff.mp gate.2 v hit) scope
      exact ⟨t,Runs.sequence (normal first) later,apart⟩
  required := by
    intro cs s f out t frame run
    rw [execList] at run
    obtain ⟨_,_,one⟩ := Application.prefix_run run
    rw [exec,Act.discard] at one
    obtain ⟨_,_,head⟩ := Application.prefix_run one
    have gate := arg.required frame.base head
    refine ⟨gate,after_iff.mpr ?_⟩
    intro v hit
    have first := arg.runs gate frame.base
    rw [hit] at first
    exact tail.required frame ((Application.next_iff (normal first)).mp run)

end JsProof.JSCert.FlowBridge.ExpressionStmt
