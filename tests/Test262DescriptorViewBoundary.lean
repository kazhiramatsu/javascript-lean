import Test262DescriptorView
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorView.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (DescriptorView.parse ts).isSome

theorem excluded_root_global : admitted r#"var one = 1; var out = {}; Object.defineProperty(Object.prototype, "value", {get:function() {return this.one;}}); Object.defineProperty(out, "v", this); assert.sameValue(out.v, undefined);"# = false := by kernel_rfl
theorem excluded_global_decl : admitted r#"var value = 42; var target = {}; Object.defineProperty(target, "x", this); assert.sameValue(target.x, undefined);"# = false := by kernel_rfl
theorem excluded_global_alias : admitted r#"var g = this; assert.sameValue(g.h, undefined);"# = false := by kernel_rfl
theorem excluded_shadow_intrinsic : admitted r#"var Math = {}; Math.foo = 1; assert.sameValue(Math.foo, 1);"# = false := by kernel_rfl
theorem excluded_clock : admitted r#"var d = new Date(); assert.sameValue(d.getTime, undefined);"# = false := by kernel_rfl
theorem excluded_json_hidden : admitted r#"var x = JSON; assert.sameValue(x.parse, undefined);"# = false := by kernel_rfl
theorem excluded_malformed_regexp : admitted r#"var x = new RegExp("*"); assert.sameValue(x.field, undefined);"# = false := by kernel_rfl
theorem excluded_invalid_array : admitted r#"var x = new Array(-1); assert.sameValue(x.field, undefined);"# = false := by kernel_rfl
theorem excluded_index_hidden : admitted r#"var x = new String("hello"); assert.sameValue(x["0"], undefined);"# = false := by kernel_rfl
theorem excluded_malformed_tail : admitted r#"var out = {}; Date.prototype.value = 13; var d = new Date(); Object.defineProperty(out, "seen", d); assert.sameValue(out.seen, 13); broken("# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorView.Boundary.excluded_root_global
#print axioms JsProof.Test262.DescriptorView.Boundary.excluded_global_decl
#print axioms JsProof.Test262.DescriptorView.Boundary.excluded_global_alias
#print axioms JsProof.Test262.DescriptorView.Boundary.excluded_shadow_intrinsic
#print axioms JsProof.Test262.DescriptorView.Boundary.excluded_clock
#print axioms JsProof.Test262.DescriptorView.Boundary.excluded_json_hidden
#print axioms JsProof.Test262.DescriptorView.Boundary.excluded_malformed_regexp
#print axioms JsProof.Test262.DescriptorView.Boundary.excluded_invalid_array
#print axioms JsProof.Test262.DescriptorView.Boundary.excluded_index_hidden
#print axioms JsProof.Test262.DescriptorView.Boundary.excluded_malformed_tail

end JsProof.Test262.DescriptorView.Boundary
