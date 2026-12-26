import Test262DirectConstructors
import Test262Methods
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DirectConstructors.Tests

private def checked (source : String) : Bool :=
  match Arrow.lexAll source with
  | .ok ts => match parse ts with
    | some (ss@(_ :: _)) => check Properties.standard ss
    | _ => false
  | .error _ => false

theorem function_capabilities :
    Prototype.function.slots.call = true ∧ Prototype.function.slots.construct = false := ⟨rfl,rfl⟩

theorem two_roots :
    checked "assert.throws(TypeError, () => { new Array.prototype.map(); }); assert.throws(TypeError, function() { new Reflect.get({}); });" = true := by kernel_rfl

theorem actual_constructor :
    checked "assert.throws(TypeError, () => { new Array.prototype.constructor(); });" = false := by kernel_rfl

theorem unknown_name :
    checked "assert.throws(TypeError, () => { new Object.notAStandardEntry(); });" = false := by kernel_rfl

theorem invalid_callback :
    checked "assert.throws(TypeError, () => { new Object.assign({}); throw\nnew Test262Error(); });" = false := by kernel_rfl

theorem invalid_followup :
    checked "assert.throws(TypeError, () => { new Object.assign({}); }); new Object();" = false := by kernel_rfl

theorem wrong_error :
    checked "assert.throws(Test262Error, () => { new Object.assign({}); });" = false := by kernel_rfl

end JsProof.Test262.DirectConstructors.Tests

#print axioms JsProof.Test262.DirectConstructors.Prototype.no_construct
#print axioms JsProof.Test262.DirectConstructors.finish_iff
#print axioms JsProof.Test262.DirectConstructors.Statement.run
#print axioms JsProof.Test262.DirectConstructors.Evaluated.checked
#print axioms JsProof.Test262.DirectConstructors.Evaluated.result
#print axioms JsProof.Test262.DirectConstructors.runs_iff
#print axioms JsProof.Test262.DirectConstructors.pass
#print axioms JsProof.Test262.DirectConstructors.Tests.function_capabilities
#print axioms JsProof.Test262.DirectConstructors.Tests.two_roots
#print axioms JsProof.Test262.DirectConstructors.Tests.actual_constructor
#print axioms JsProof.Test262.DirectConstructors.Tests.unknown_name
#print axioms JsProof.Test262.DirectConstructors.Tests.invalid_callback
#print axioms JsProof.Test262.DirectConstructors.Tests.invalid_followup
#print axioms JsProof.Test262.DirectConstructors.Tests.wrong_error
