import Test262DescriptorView
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorView.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorView.parse ts
  return DescriptorView.check m helper p

theorem inherit_date : checked .both false r#"var out = {}; Date.prototype.value = 13; var d = new Date(); Object.defineProperty(out, "seen", d); assert.sameValue(out.seen, 13);"# = some true := by kernel_rfl
theorem inherit_error : checked .both false r#"var box = {}; var tag = "untouched"; Error.prototype.set = function(v) { tag = v; }; var src = new URIError(); Object.defineProperties(box, {cursor: src}); box.cursor = "updated"; assert.sameValue(tag, "updated");"# = some true := by kernel_rfl
theorem global_explicit : checked .both false r#"var target = {}; this.value = "sample"; Object.defineProperty(target,"answer",this); assert.sameValue(target.answer,"sample");"# = some true := by kernel_rfl
theorem write_math : checked .both false r#"var dst = {}; Math.writable = true; Object.defineProperty(dst, "datum", Math); dst.datum = "edited"; assert.sameValue(dst.datum,"edited");"# = some true := by kernel_rfl
theorem walk_json : checked .both false r#"var target = {}; var found = false; Object.defineProperty(target,"mark",{enumerable:JSON}); for(var k in target) {if (k === "mark") {found = true;}} assert(found);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorView.Ordinary.inherit_date
#print axioms JsProof.Test262.DescriptorView.Ordinary.inherit_error
#print axioms JsProof.Test262.DescriptorView.Ordinary.global_explicit
#print axioms JsProof.Test262.DescriptorView.Ordinary.write_math
#print axioms JsProof.Test262.DescriptorView.Ordinary.walk_json

end JsProof.Test262.DescriptorView.Ordinary
