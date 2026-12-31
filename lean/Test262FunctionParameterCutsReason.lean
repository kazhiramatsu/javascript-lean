import Test262FunctionParameterCutsParameters

/-! Exact evidence at the failed parse goal. The body branch contains a completed scan of an empty FormalParameters. The template branch includes the successfully scanned initializer prefix. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionParameterCuts
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open Iteration

open FunctionEarlyEval (inside Inside nested)
inductive Conflict (p : Pair) : Fault → Prop where
  | block :
    p.param = 47::42::rest → nested p.param = none →
    (JsProof.Test262.Runtime.Lex.read false false '/' ((p.param.drop 1).map Char.ofNat)).isNone = true →
    Conflict p .comment
  | tick : nested p.param = none → lastTick p.param = some stem →
      Inside stem [⟨.word x,l⟩,⟨.eq,m⟩] → identifier x = true → Conflict p .template
  | close : Inside p.param (⟨.rp,l⟩::rest) → Conflict p .close
  | expression : Inside p.param [⟨.word x,l⟩,⟨.eq,m⟩,⟨.word "function",n⟩,⟨.lp,k⟩] →
      identifier x = true → Conflict p .expression
  | body : Inside p.param [] → Inside (bodyText p) (⟨.rp,l⟩::rest) → Conflict p .body

theorem allowed {b : Bool} {x v : α}
    (ok : (do guard b; pure x : Option α) = some v) : b = true ∧ x = v := by
  cases b <;> cases ok
  exact ⟨rfl,rfl⟩

end JsProof.Test262.FunctionParameterCuts
