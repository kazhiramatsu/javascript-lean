import Test262DescriptorView
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorView.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorView.parse ts
  return DescriptorView.check m helper p

theorem wrong_direct : checked .both false r#"var out = {}; Date.prototype.value = 13; var d = new Date(); Object.defineProperty(out, "seen", d); assert.sameValue(out.seen, 14);"# = some false := by kernel_rfl
theorem wrong_set : checked .both false r#"var box = {}; var tag = "untouched"; Error.prototype.set = function(v) { tag = v; }; var src = new URIError(); Object.defineProperties(box, {cursor: src}); box.cursor = "updated"; assert.sameValue(tag, "untouched");"# = some false := by kernel_rfl
theorem wrong_helper : checked .both true r#"var target = {}; var src = new Boolean(false); src.enumerable = true; Object.defineProperty(target,"x",src); verifyProperty(target,"x",{value:undefined,writable:true,enumerable:true,configurable:false});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorView.Wrong.wrong_direct
#print axioms JsProof.Test262.DescriptorView.Wrong.wrong_set
#print axioms JsProof.Test262.DescriptorView.Wrong.wrong_helper

end JsProof.Test262.DescriptorView.Wrong
