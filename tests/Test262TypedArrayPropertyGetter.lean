import Test262TypedArrayProperty
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayProperties.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem getter_name_buffer : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray.prototype,'buffer');verifyProperty(d.get,'name',{value:'get buffer',writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem getter_bad_name_buffer : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray.prototype,'buffer');verifyProperty(d.get,'name',{value:'buffer',writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem getter_length_buffer : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray.prototype,'buffer');verifyProperty(d.get,'length',{value:0,writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem getter_bad_length_buffer : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray.prototype,'buffer');verifyProperty(d.get,'length',{value:1,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem getter_hidden_buffer : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray.prototype,'buffer');assert.sameValue(d.set,undefined);assert.sameValue(typeof d.get,'function');verifyNotEnumerable(TypedArray.prototype,'buffer');verifyConfigurable(TypedArray.prototype,'buffer');"# = some true := by kernel_rfl

theorem getter_name_tag : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag);verifyProperty(d.get,'name',{value:'get [Symbol.toStringTag]',writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem getter_bad_name_tag : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag);verifyProperty(d.get,'name',{value:'[Symbol.toStringTag]',writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem getter_length_tag : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag);verifyProperty(d.get,'length',{value:0,writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem getter_bad_length_tag : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag);verifyProperty(d.get,'length',{value:1,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem getter_hidden_tag : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.toStringTag);assert.sameValue(d.set,undefined);assert.sameValue(typeof d.get,'function');verifyNotEnumerable(TypedArray.prototype,Symbol.toStringTag);verifyConfigurable(TypedArray.prototype,Symbol.toStringTag);"# = some true := by kernel_rfl

theorem getter_name_species : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray,Symbol.species);verifyProperty(d.get,'name',{value:'get [Symbol.species]',writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem getter_bad_name_species : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray,Symbol.species);verifyProperty(d.get,'name',{value:'[Symbol.species]',writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem getter_length_species : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray,Symbol.species);verifyProperty(d.get,'length',{value:0,writable:false,enumerable:false,configurable:true});"# = some true := by kernel_rfl

theorem getter_bad_length_species : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray,Symbol.species);verifyProperty(d.get,'length',{value:1,writable:false,enumerable:false,configurable:true});"# = some false := by kernel_rfl

theorem getter_hidden_species : checked r#"var d=Object.getOwnPropertyDescriptor(TypedArray,Symbol.species);assert.sameValue(d.set,undefined);assert.sameValue(typeof d.get,'function');verifyNotEnumerable(TypedArray,Symbol.species);verifyConfigurable(TypedArray,Symbol.species);"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayProperties.Controls

#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_name_buffer
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_bad_name_buffer
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_length_buffer
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_bad_length_buffer
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_hidden_buffer
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_name_tag
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_bad_name_tag
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_length_tag
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_bad_length_tag
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_hidden_tag
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_name_species
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_bad_name_species
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_length_species
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_bad_length_species
#print axioms JsProof.Test262.TypedArrayProperties.Controls.getter_hidden_species
