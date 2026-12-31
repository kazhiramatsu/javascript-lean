import Test262FunctionEvalWithParamCall

/-! Only the missing-argument case is admitted. The value completion of the call is the with and eval completion. Initialize a with this value and return a from f. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionEvalWithParam
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open Objects.Compound.Env (Record Context Resolves resolve read)
open AsyncActivation (Receiver bindThis)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

inductive Defaulted (allowed : Bool) (b : Body) : List V → V → Prop where
  | start :
    allowed = true →
    ScopeEval.Instantiated false interval "g" .caller →
    Called b out →
    Defaulted allowed b [] out

theorem defaulted (b : Body) (v : V) :
    Defaulted true b [] v ↔ v = result b := by
  constructor
  · intro run
    cases run with | start _ _ out => exact forced out
  · intro eq
    rw [eq]
    exact .start rfl declared (called _)

theorem denied (b : Body) (v : V) : ¬ Defaulted false b [] v := by
  intro run
  cases run with | start h _ _ => cases h

end JsProof.Test262.FunctionEvalWithParam
