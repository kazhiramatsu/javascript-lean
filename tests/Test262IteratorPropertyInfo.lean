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

theorem info_box : checked r#"var iterProto=Object.getPrototypeOf(new String()[Symbol.iterator]());verifyProperty(iterProto.next,'name',{value:'next',configurable:true,enumerable:false,writable:false});"# = some true := by kernel_rfl

theorem info_rx : checked r#"var iterProto=Object.getPrototypeOf(/./[Symbol.matchAll]('b'));verifyProperty(iterProto.next,'length',{value:0,configurable:true,enumerable:false,writable:false});"# = some true := by kernel_rfl

theorem info_next : checked r#"var iterProto=Object.getPrototypeOf(/./[Symbol.matchAll]('b'));assert.sameValue(typeof iterProto.next,'function');verifyProperty(iterProto,'next',{enumerable:false,writable:true,configurable:true});"# = some true := by kernel_rfl

end JsProof.Test262.IteratorProperty.Controls

#print axioms JsProof.Test262.IteratorProperty.Controls.info_box
#print axioms JsProof.Test262.IteratorProperty.Controls.info_rx
#print axioms JsProof.Test262.IteratorProperty.Controls.info_next
