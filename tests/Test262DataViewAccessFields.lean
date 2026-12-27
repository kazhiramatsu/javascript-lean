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

theorem fields_setter : checked r#"var record=Object.getOwnPropertyDescriptor(DataView.prototype,"byteOffset"); assert.sameValue(record.set, undefined); assert.sameValue(typeof record.get, "function"); verifyNotEnumerable(DataView.prototype,"byteOffset"); verifyConfigurable(DataView.prototype,"byteOffset");"# = some true := by kernel_rfl

theorem fields_setter_wrong : checked r#"var record=Object.getOwnPropertyDescriptor(DataView.prototype,"byteOffset"); assert.sameValue(record.set, null); assert.sameValue(typeof record.get, "function"); verifyNotEnumerable(DataView.prototype,"byteOffset"); verifyConfigurable(DataView.prototype,"byteOffset");"# = some false := by kernel_rfl

theorem fields_getter : checked r#"var record=Object.getOwnPropertyDescriptor(DataView.prototype,"byteOffset"); assert.sameValue(record.set, undefined); assert.sameValue(typeof record.get, "function"); verifyNotEnumerable(DataView.prototype,"byteOffset"); verifyConfigurable(DataView.prototype,"byteOffset");"# = some true := by kernel_rfl

theorem fields_getter_wrong : checked r#"var record=Object.getOwnPropertyDescriptor(DataView.prototype,"byteOffset"); assert.sameValue(record.set, undefined); assert.sameValue(typeof record.get, "object"); verifyNotEnumerable(DataView.prototype,"byteOffset"); verifyConfigurable(DataView.prototype,"byteOffset");"# = some false := by kernel_rfl

theorem fields_length : checked r#"var record=Object.getOwnPropertyDescriptor(DataView.prototype,"byteOffset"); verifyProperty(record.get,"length",{enumerable:false, configurable:true, writable:false, value:0,});"# = some true := by kernel_rfl

theorem fields_length_wrong : checked r#"var record=Object.getOwnPropertyDescriptor(DataView.prototype,"byteOffset"); verifyProperty(record.get,"length",{enumerable:false, configurable:true, writable:false, value:1,});"# = some false := by kernel_rfl

theorem fields_name : checked r#"var record=Object.getOwnPropertyDescriptor(DataView.prototype,"byteOffset"); verifyProperty(record.get,"name",{enumerable:false, configurable:true, writable:false, value:"get byteOffset",});"# = some true := by kernel_rfl

theorem fields_name_wrong : checked r#"var record=Object.getOwnPropertyDescriptor(DataView.prototype,"byteOffset"); verifyProperty(record.get,"name",{enumerable:false, configurable:true, writable:false, value:"byteOffset",});"# = some false := by kernel_rfl

theorem fields_readonly : checked r#"var record=Object.getOwnPropertyDescriptor(DataView.prototype,"byteOffset"); verifyProperty(record.get,"length",{enumerable:false, configurable:true, writable:false, value:0,});"# = some true := by kernel_rfl

theorem fields_readonly_wrong : checked r#"var record=Object.getOwnPropertyDescriptor(DataView.prototype,"byteOffset"); verifyProperty(record.get,"length",{enumerable:false, configurable:true, writable:true, value:0,});"# = some false := by kernel_rfl

end JsProof.Test262.DataViewAccess.Controls

#print axioms JsProof.Test262.DataViewAccess.Controls.fields_setter
#print axioms JsProof.Test262.DataViewAccess.Controls.fields_setter_wrong
#print axioms JsProof.Test262.DataViewAccess.Controls.fields_getter
#print axioms JsProof.Test262.DataViewAccess.Controls.fields_getter_wrong
#print axioms JsProof.Test262.DataViewAccess.Controls.fields_length
#print axioms JsProof.Test262.DataViewAccess.Controls.fields_length_wrong
#print axioms JsProof.Test262.DataViewAccess.Controls.fields_name
#print axioms JsProof.Test262.DataViewAccess.Controls.fields_name_wrong
#print axioms JsProof.Test262.DataViewAccess.Controls.fields_readonly
#print axioms JsProof.Test262.DataViewAccess.Controls.fields_readonly_wrong
