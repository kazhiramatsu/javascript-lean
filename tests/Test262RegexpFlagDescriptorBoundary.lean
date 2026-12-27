import Test262RegexpFlagDescriptor
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegexpFlagDescriptor.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem no_asi : accepted "var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(rx.propertyIsEnumerable('dotAll'),false);var hits=0 for(var nm in rx){if(nm==='dotAll'){hits++}}assert.sameValue(hits,0);" = false := by kernel_rfl

theorem wrong_alias : accepted "var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(delete other.dotAll,true);assert.sameValue(rx.hasOwnProperty('dotAll'),false);" = false := by kernel_rfl

theorem different_property : accepted "var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(delete rx.sticky,true);assert.sameValue(rx.hasOwnProperty('dotAll'),false);" = false := by kernel_rfl

theorem rebound : accepted "var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(rx.propertyIsEnumerable('dotAll'),false);var rx=0\nfor(var nm in rx){if(nm==='dotAll'){rx++}}assert.sameValue(rx,0);" = false := by kernel_rfl

theorem shadow : accepted "var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(rx.propertyIsEnumerable('dotAll'),false);var hits=0\nfor(var assert in rx){if(assert==='dotAll'){hits++}}assert.sameValue(hits,0);" = false := by kernel_rfl

theorem loose : accepted "var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(rx.propertyIsEnumerable('dotAll'),false);var hits=0\nfor(var nm in rx){if(nm=='dotAll'){hits++}}assert.sameValue(hits,0);" = false := by kernel_rfl

theorem wrong_key : accepted "var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(rx.propertyIsEnumerable('dotAll'),false);var hits=0\nfor(var nm in rx){if(nm==='global'){hits++}}assert.sameValue(hits,0);" = false := by kernel_rfl

theorem no_snapshot : accepted "var bound=Object.getOwnPropertyDescriptor(RegExp.prototype,'hasIndices');" = false := by kernel_rfl

theorem also : accepted "var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(delete rx.dotAll,true);assert.sameValue(rx.hasOwnProperty('dotAll'),false);delete rx.sticky;" = false := by kernel_rfl

theorem missing_for : accepted "var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);" = false := by kernel_rfl

theorem unknown : accepted "var bound=Object.getOwnPropertyDescriptor(RegExp.prototype,'test');assert.sameValue(bound.configurable,true);" = false := by kernel_rfl

end JsProof.Test262.RegexpFlagDescriptor.Boundary

#print axioms JsProof.Test262.RegexpFlagDescriptor.Boundary.no_asi
#print axioms JsProof.Test262.RegexpFlagDescriptor.Boundary.wrong_alias
#print axioms JsProof.Test262.RegexpFlagDescriptor.Boundary.different_property
#print axioms JsProof.Test262.RegexpFlagDescriptor.Boundary.rebound
#print axioms JsProof.Test262.RegexpFlagDescriptor.Boundary.shadow
#print axioms JsProof.Test262.RegexpFlagDescriptor.Boundary.loose
#print axioms JsProof.Test262.RegexpFlagDescriptor.Boundary.wrong_key
#print axioms JsProof.Test262.RegexpFlagDescriptor.Boundary.no_snapshot
#print axioms JsProof.Test262.RegexpFlagDescriptor.Boundary.also
#print axioms JsProof.Test262.RegexpFlagDescriptor.Boundary.missing_for
#print axioms JsProof.Test262.RegexpFlagDescriptor.Boundary.unknown
