import Test262Reflexivity
import Test262CallableKeys

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.CallableKeyTests
open Objects Objects.CallableKeys

def units (s : String) := (JsProof.bytes s).map Char.toNat

def model (visible : Bool) (right : String) : Host where
  source id := some (units (if id = 0 then "async () => {}" else right))
  available _ := visible
  fallback id := units (if id = 0 then "function a() { [native code] }"
                        else "function b() { [native code] }")

def record (policy : Host) :=
  pair none (policy.key 0) (policy.key 1) (.object 0) (.object 1)

theorem same_source : (record (model true "async () => {}")).ownKeys.length = 1 := by kernel_rfl
theorem white_space : (record (model true "async () => { }")).ownKeys.length = 2 := by kernel_rfl
theorem hidden_source : (record (model false "async () => {}")).ownKeys.length = 2 := by kernel_rfl
theorem same_fallback : (record {model false "async () => {}" with
    fallback := fun _ => units "function () { [native code] }"}).ownKeys.length = 1 := by kernel_rfl

end JsProof.Test262.CallableKeyTests

#print axioms JsProof.Test262.CallableKeyTests.same_source
#print axioms JsProof.Test262.CallableKeyTests.white_space
#print axioms JsProof.Test262.CallableKeyTests.hidden_source
#print axioms JsProof.Test262.CallableKeyTests.same_fallback
#print axioms JsProof.Test262.ComputedAsync.host_key
#print axioms JsProof.Test262.ComputedAsync.visible_collision
#print axioms JsProof.Objects.CallableKeys.Converted.iff
#print axioms JsProof.Objects.CallableKeys.visible_iff
#print axioms JsProof.Objects.CallableKeys.hidden_iff
#print axioms JsProof.Objects.CallableKeys.collision_iff
#print axioms JsProof.Objects.CallableKeys.fill
#print axioms JsProof.Objects.CallableKeys.Filled.get
#print axioms JsProof.Objects.CallableKeys.Filled.overwritten_iff
