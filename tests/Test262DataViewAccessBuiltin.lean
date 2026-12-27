import Test262DataViewAccess
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewAccess.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem builtin_arity : checked r#"verifyPrimordialProperty(DataView.prototype.setUint16,"length",{value:2,enumerable:false, configurable:true, writable:false});"# = some true := by kernel_rfl

theorem builtin_arity_wrong : checked r#"verifyPrimordialProperty(DataView.prototype.setUint16,"length",{value:1,enumerable:false, configurable:true, writable:false});"# = some false := by kernel_rfl

theorem builtin_tag : checked r#"assert.sameValue(DataView.prototype[Symbol.toStringTag],"DataView"); verifyProperty(DataView.prototype, Symbol.toStringTag, {enumerable:false, configurable:true, writable:false});"# = some true := by kernel_rfl

theorem builtin_tag_wrong : checked r#"assert.sameValue(DataView.prototype[Symbol.toStringTag],"Dataview"); verifyProperty(DataView.prototype, Symbol.toStringTag, {enumerable:false, configurable:true, writable:false});"# = some false := by kernel_rfl

theorem builtin_configurable : checked r#"assert.sameValue(DataView.prototype[Symbol.toStringTag],"DataView"); verifyProperty(DataView.prototype, Symbol.toStringTag, {enumerable:false, configurable:true, writable:false});"# = some true := by kernel_rfl

theorem builtin_configurable_wrong : checked r#"assert.sameValue(DataView.prototype[Symbol.toStringTag],"DataView"); verifyProperty(DataView.prototype, Symbol.toStringTag, {enumerable:false, configurable:false, writable:false});"# = some false := by kernel_rfl

theorem builtin_enumerable : checked r#"assert.sameValue(DataView.prototype[Symbol.toStringTag],"DataView"); verifyProperty(DataView.prototype, Symbol.toStringTag, {enumerable:false, configurable:true, writable:false});"# = some true := by kernel_rfl

theorem builtin_enumerable_wrong : checked r#"assert.sameValue(DataView.prototype[Symbol.toStringTag],"DataView"); verifyProperty(DataView.prototype, Symbol.toStringTag, {enumerable:true, configurable:true, writable:false});"# = some false := by kernel_rfl

theorem builtin_duplicate_observation : checked r#"assert.sameValue(DataView.prototype[Symbol.toStringTag],"DataView"); verifyProperty(DataView.prototype, Symbol.toStringTag, {enumerable:false, configurable:true, writable:false,value:"DataView"});"# = some true := by kernel_rfl

theorem builtin_duplicate_observation_wrong : checked r#"assert.sameValue(DataView.prototype[Symbol.toStringTag],"DataView"); verifyProperty(DataView.prototype, Symbol.toStringTag, {enumerable:false, configurable:true, writable:false,value:"View"});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewAccess.Controls

#print axioms JsProof.Test262.DataViewAccess.Controls.builtin_arity
#print axioms JsProof.Test262.DataViewAccess.Controls.builtin_arity_wrong
#print axioms JsProof.Test262.DataViewAccess.Controls.builtin_tag
#print axioms JsProof.Test262.DataViewAccess.Controls.builtin_tag_wrong
#print axioms JsProof.Test262.DataViewAccess.Controls.builtin_configurable
#print axioms JsProof.Test262.DataViewAccess.Controls.builtin_configurable_wrong
#print axioms JsProof.Test262.DataViewAccess.Controls.builtin_enumerable
#print axioms JsProof.Test262.DataViewAccess.Controls.builtin_enumerable_wrong
#print axioms JsProof.Test262.DataViewAccess.Controls.builtin_duplicate_observation
#print axioms JsProof.Test262.DataViewAccess.Controls.builtin_duplicate_observation_wrong
