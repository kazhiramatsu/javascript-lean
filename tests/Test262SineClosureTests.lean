import Test262SineClosure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.SineClosure.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false




set_option exponentiation.threshold 4096


def probe (expected : String) :=
  "if(typeof sinx!=='" ++ expected ++ "'){throw new Test262Error('binding'+typeof sinx);}"

def nested (line want : String) :=
  probe "undefined" ++ "var __val=function derivative(f,dx){return" ++ line ++
  "function(x){return(f(x+dx)-f(x))/dx;};}(function sinx(x){return Math.sin(x);},.0001)" ++
  "(0.5);" ++ probe want

theorem hidden : accepted (nested " " "undefined") = true := by kernel_rfl
theorem escaped : accepted (nested " " "function") = false := by kernel_rfl
theorem early_return : accepted (nested "/*\n*/" "undefined") = false := by kernel_rfl
theorem signed_zero (i : Approx) :
    sine i .negZero = .negZero ∧ sine i .posZero = .posZero := ⟨rfl,rfl⟩
theorem direct (i : Approx) (x : Values.Number) :
    calculate i false (callback true) x = calculate i true (callback false) x :=
  (calls i false true x).trans (calls i true false x).symm


end JsProof.Test262.SineClosure.Tests

#print axioms JsProof.Test262.SineClosure.delta
#print axioms JsProof.Test262.SineClosure.half
#print axioms JsProof.Test262.SineClosure.rounded
#print axioms JsProof.Test262.SineClosure.units
#print axioms JsProof.Test262.SineClosure.add_finite
#print axioms JsProof.Test262.SineClosure.add_total
#print axioms JsProof.Test262.SineClosure.delta_positive
#print axioms JsProof.Test262.SineClosure.divide_total
#print axioms JsProof.Test262.SineClosure.difference
#print axioms JsProof.Test262.SineClosure.difference_total
#print axioms JsProof.Test262.SineClosure.Approx
#print axioms JsProof.Test262.SineClosure.sine
#print axioms JsProof.Test262.SineClosure.exact_cases
#print axioms JsProof.Test262.SineClosure.approximate
#print axioms JsProof.Test262.SineClosure.wrap
#print axioms JsProof.Test262.SineClosure.math
#print axioms JsProof.Test262.SineClosure.builtins
#print axioms JsProof.Test262.SineClosure.HeapIds
#print axioms JsProof.Test262.SineClosure.allocate
#print axioms JsProof.Test262.SineClosure.allocated
#print axioms JsProof.Test262.SineClosure.realm
#print axioms JsProof.Test262.SineClosure.privateScope
#print axioms JsProof.Test262.SineClosure.wrapper
#print axioms JsProof.Test262.SineClosure.factory
#print axioms JsProof.Test262.SineClosure.returned
#print axioms JsProof.Test262.SineClosure.names
#print axioms JsProof.Test262.SineClosure.lookupMethod
#print axioms JsProof.Test262.SineClosure.method
#print axioms JsProof.Test262.SineClosure.invoke
#print axioms JsProof.Test262.SineClosure.invoke_both
#print axioms JsProof.Test262.SineClosure.Sample
#print axioms JsProof.Test262.SineClosure.calculate
#print axioms JsProof.Test262.SineClosure.callback
#print axioms JsProof.Test262.SineClosure.apply_callback
#print axioms JsProof.Test262.SineClosure.compute
#print axioms JsProof.Test262.SineClosure.calls
#print axioms JsProof.Test262.SineClosure.Computes
#print axioms JsProof.Test262.SineClosure.compute_iff
#print axioms JsProof.Test262.SineClosure.calculate_iff
#print axioms JsProof.Test262.SineClosure.total
#print axioms JsProof.Test262.SineClosure.Computes.unique
#print axioms JsProof.Test262.SineClosure.global
#print axioms JsProof.Test262.SineClosure.visible
#print axioms JsProof.Test262.SineClosure.write
#print axioms JsProof.Test262.SineClosure.installed
#print axioms JsProof.Test262.SineClosure.Program
#print axioms JsProof.Test262.SineClosure.Result
#print axioms JsProof.Test262.SineClosure.run
#print axioms JsProof.Test262.SineClosure.hiddenName
#print axioms JsProof.Test262.SineClosure.completed
#print axioms JsProof.Test262.SineClosure.scope
#print axioms JsProof.Test262.SineClosure.Observed
#print axioms JsProof.Test262.SineClosure.check
#print axioms JsProof.Test262.SineClosure.check_iff
#print axioms JsProof.Test262.SineClosure.tiny
#print axioms JsProof.Test262.SineClosure.divide
#print axioms JsProof.Test262.SineClosure.piece
#print axioms JsProof.Test262.SineClosure.scan
#print axioms JsProof.Test262.SineClosure.lex
#print axioms JsProof.Test262.SineClosure.Read.factory
#print axioms JsProof.Test262.SineClosure.Read.inspect
#print axioms JsProof.Test262.SineClosure.Read.script
#print axioms JsProof.Test262.SineClosure.parse
#print axioms JsProof.Test262.SineClosure.parse_iff
#print axioms JsProof.Test262.SineClosure.Pass
#print axioms JsProof.Test262.SineClosure.pass_both
#print axioms JsProof.Test262.SineClosure.replay
#print axioms JsProof.Test262.SineClosure.Pass.result
#print axioms JsProof.Test262.SineClosure.Tests.hidden
#print axioms JsProof.Test262.SineClosure.Tests.escaped
#print axioms JsProof.Test262.SineClosure.Tests.early_return
#print axioms JsProof.Test262.SineClosure.Tests.signed_zero
#print axioms JsProof.Test262.SineClosure.Tests.direct
