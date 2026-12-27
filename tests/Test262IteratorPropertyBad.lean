import Test262IteratorProperty
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IteratorProperty.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_name : checked r#"var iterProto=Object.getPrototypeOf('abc'[Symbol.iterator]());verifyProperty(iterProto.next,'name',{value:'iterator',configurable:true,enumerable:false,writable:false});"# = some false := by kernel_rfl

theorem bad_tag : checked r#"var iterProto=Object.getPrototypeOf(/./[Symbol.matchAll]('b'));assert.sameValue(iterProto[Symbol.toStringTag],'String Iterator');verifyProperty(iterProto,Symbol.toStringTag,{configurable:true,enumerable:false,writable:false,});"# = some false := by kernel_rfl

theorem bad_kind : checked r#"var iterProto=Object.getPrototypeOf(/./[Symbol.matchAll]('b'));assert.sameValue(typeof iterProto.next,'object');verifyProperty(iterProto,'next',{enumerable:false,writable:true,configurable:true});"# = some false := by kernel_rfl

theorem bad_width : checked r#"var iterProto=Object.getPrototypeOf(new String()[Symbol.iterator]());verifyProperty(iterProto.next,'length',{value:1,configurable:true,enumerable:false,writable:false});"# = some false := by kernel_rfl

theorem bad_config : checked r#"var iterProto=Object.getPrototypeOf(/./[Symbol.matchAll]('b'));verifyProperty(iterProto.next,'name',{value:'next',configurable:false,enumerable:false,writable:false});"# = some false := by kernel_rfl

end JsProof.Test262.IteratorProperty.Controls

#print axioms JsProof.Test262.IteratorProperty.Controls.bad_name
#print axioms JsProof.Test262.IteratorProperty.Controls.bad_tag
#print axioms JsProof.Test262.IteratorProperty.Controls.bad_kind
#print axioms JsProof.Test262.IteratorProperty.Controls.bad_width
#print axioms JsProof.Test262.IteratorProperty.Controls.bad_config
