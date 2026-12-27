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

theorem tag_text : checked r#"var iterProto=Object.getPrototypeOf('abc'[Symbol.iterator]());assert.sameValue(iterProto[Symbol.toStringTag],'String Iterator');verifyProperty(iterProto,Symbol.toStringTag,{configurable:true,enumerable:false,writable:false,});"# = some true := by kernel_rfl

theorem tag_regexp : checked r#"var iterProto=Object.getPrototypeOf(/./[Symbol.matchAll]('b'));assert.sameValue(iterProto[Symbol.toStringTag],'RegExp String Iterator');verifyProperty(iterProto,Symbol.toStringTag,{configurable:true,enumerable:false,writable:false,});"# = some true := by kernel_rfl

end JsProof.Test262.IteratorProperty.Controls

#print axioms JsProof.Test262.IteratorProperty.Controls.tag_text
#print axioms JsProof.Test262.IteratorProperty.Controls.tag_regexp
