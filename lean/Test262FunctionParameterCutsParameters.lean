import Test262FunctionParameterCutsGrammar

/-! A failed parse alone never proves an error. Require a witness of an unmatched closing parenthesis, incomplete function, open comment or unclosed template. Only after accepting empty parameters may the padded body be diagnosed. -/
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

inductive Fault where
  | comment
  | template
  | close
  | expression
  | body
  deriving Lean.ToExpr, DecidableEq

def lastTick : Text → Option Text
  | [] => none
  | [96] => some []
  | 96::_ => none
  | h::t => return h::(← lastTick t)

theorem final_tick {s stem} (ok : lastTick s = some stem) : s = stem ++ [96] := by
  induction s generalizing stem with
  | nil => cases ok
  | cons c cs ih =>
    rw [lastTick.eq_def] at ok
    split at ok
    · cases ok
    · rename_i eq
      cases eq
      cases ok
      rfl
    · cases ok
    · rename_i eq
      cases eq
      obtain ⟨tail,enough,last⟩ := Assign.bind_some_iff.mp ok
      cases last
      rw [ih enough]
      rfl

end JsProof.Test262.FunctionParameterCuts
