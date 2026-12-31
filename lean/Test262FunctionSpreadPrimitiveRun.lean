import Test262FunctionSpreadPrimitiveRead

/-! Check the loop's visited values against the source array, then account for every exception assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionSpreadPrimitive
open Objects
open Values (Datum Text)


open Iteration
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def check (p : Program) :=
  let xs := p.items.map Atom.value
  decide (visit p.items = some xs) && xs.all fun v => caught v p.typeError

def Verified (p : Program) :=
  Traversed p.items ∧ Loop p.typeError (p.items.map Atom.value)

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨traversed (of_decide_eq_true a),loop b⟩

end JsProof.Test262.FunctionSpreadPrimitive
