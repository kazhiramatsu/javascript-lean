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

def completion : Comma.Result → Pieces.Outcome
  | .ok _ => .ok []
  | .error e => .error (.error e)

def discard (arg : Test m keys e) : Pieces.Piece m keys rights (.expr e) where
  compute f := completion (arg.compute f)
  needs := arg.needs
  covered := arg.covered
  runs := by
    intro cs s f gate scope
    have first := arg.runs gate scope.base
    cases hit : arg.compute f with
    | error err =>
      rw [hit] at first
      refine ⟨s,?_,rfl,rfl,trivial⟩
      rw [exec,Act.discard]
      exact Application.stop first
    | ok v =>
      rw [hit] at first
      exact ⟨s,normal first,rfl,rfl,Journal.Valid.nil,rfl⟩
  required := by
    intro cs s f out t frame run
    rw [exec,Act.discard] at run
    obtain ⟨_,_,head⟩ := Application.prefix_run run
    exact arg.required frame.base head

end JsProof.JSCert.FlowBridge.ExpressionStmt
