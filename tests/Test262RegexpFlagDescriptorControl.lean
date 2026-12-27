import Test262RegexpFlagDescriptor
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegexpFlagDescriptor.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem control_remove : checked r#"var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(delete rx.dotAll,true);assert.sameValue(rx.hasOwnProperty('dotAll'),false);"# = some true := by kernel_rfl

theorem control_present : checked r#"var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(delete rx.dotAll,true);assert.sameValue(rx.hasOwnProperty('dotAll'),true);"# = some false := by kernel_rfl

theorem control_delete : checked r#"var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(delete rx.dotAll,false);assert.sameValue(rx.hasOwnProperty('dotAll'),false);"# = some false := by kernel_rfl

theorem control_loop : checked r#"var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(rx.propertyIsEnumerable('dotAll'),false);var hits=0
for(var nm in rx){if(nm==='dotAll'){hits++}}assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem control_semis : checked r#"var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(rx.propertyIsEnumerable('dotAll'),false);var hits=0;for(var nm in rx){if(nm==='dotAll'){hits++;}}assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem control_count : checked r#"var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(rx.propertyIsEnumerable('dotAll'),false);var hits=0
for(var nm in rx){if(nm==='dotAll'){hits++}}assert.sameValue(hits,1);"# = some false := by kernel_rfl

theorem control_enum : checked r#"var rx=RegExp.prototype;assert.sameValue(rx.hasOwnProperty('dotAll'),true);assert.sameValue(rx.propertyIsEnumerable('dotAll'),true);var hits=0
for(var nm in rx){if(nm==='dotAll'){hits++}}assert.sameValue(hits,0);"# = some false := by kernel_rfl

end JsProof.Test262.RegexpFlagDescriptor.Controls

#print axioms JsProof.Test262.RegexpFlagDescriptor.Controls.control_remove
#print axioms JsProof.Test262.RegexpFlagDescriptor.Controls.control_present
#print axioms JsProof.Test262.RegexpFlagDescriptor.Controls.control_delete
#print axioms JsProof.Test262.RegexpFlagDescriptor.Controls.control_loop
#print axioms JsProof.Test262.RegexpFlagDescriptor.Controls.control_semis
#print axioms JsProof.Test262.RegexpFlagDescriptor.Controls.control_count
#print axioms JsProof.Test262.RegexpFlagDescriptor.Controls.control_enum
