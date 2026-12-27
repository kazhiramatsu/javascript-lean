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

theorem attrs_snapshot : checked r#"var bound=Object.getOwnPropertyDescriptor(RegExp.prototype,'hasIndices');assert.sameValue(typeof bound.get,'function');assert.sameValue(bound.set,undefined);"# = some true := by kernel_rfl

theorem attrs_kind : checked r#"var bound=Object.getOwnPropertyDescriptor(RegExp.prototype,'hasIndices');assert.sameValue(typeof bound.get,'string');"# = some false := by kernel_rfl

theorem attrs_hidden : checked r#"var bound=Object.getOwnPropertyDescriptor(RegExp.prototype,'hasIndices');assert.sameValue(bound.enumerable,true);"# = some false := by kernel_rfl

theorem attrs_config : checked r#"var bound=Object.getOwnPropertyDescriptor(RegExp.prototype,'hasIndices');assert.sameValue(bound.configurable,true);"# = some true := by kernel_rfl

end JsProof.Test262.RegexpFlagDescriptor.Controls

#print axioms JsProof.Test262.RegexpFlagDescriptor.Controls.attrs_snapshot
#print axioms JsProof.Test262.RegexpFlagDescriptor.Controls.attrs_kind
#print axioms JsProof.Test262.RegexpFlagDescriptor.Controls.attrs_hidden
#print axioms JsProof.Test262.RegexpFlagDescriptor.Controls.attrs_config
