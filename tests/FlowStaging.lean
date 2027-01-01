import FlowExecute
import Lean.Elab.Term
import Test262Reflexivity

/-! Keep the parser's reduction cache separate from the execution
cache. A proposed AST must pass its own kernel equality to the
source. The second equality checks the entire execution. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.TestStage

inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

def replay (fuel : Nat) (m : Module) : Observation :=
  match execute m fuel "go" [] with
  | .done out _ => .done out
  | .blocked reason => .blocked reason
  | .exhausted => .exhausted

def observe (fuel : Nat) (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => replay fuel m

theorem checked {fuel : Nat} {src : String} {m : Module} {out : Observation}
    (parsed : parse src = .ok m) (ran : replay fuel m = out) : observe fuel src = out := by
  rw [observe,parsed]
  exact ran

elab "stagedInput% " s:str : term => do
  match parse s.getString with
  | .ok m => return Lean.toExpr m
  | .error e => throwError "{e.code} {e.message}"

open Lean.Elab.Tactic in
elab "kernel_staged" : tactic => withMainContext do
  let some (_,lhs,_) := (← getMainTarget).eq? | throwError "expected equality"
  let .lit (.strVal source) := lhs.appArg! | throwError "expected source literal"
  let text := Lean.Syntax.mkStrLit source
  evalTactic (← `(tactic| exact checked (m := stagedInput% $text) (by kernel_rfl) (by kernel_rfl)))

end JsProof.Flow.TestStage
