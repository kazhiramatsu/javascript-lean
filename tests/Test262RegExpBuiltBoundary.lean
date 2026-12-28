import Test262RegExpBuilt
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBuilt.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_render : accepted "var z=new RegExp('hi');assert.sameValue(z.source,'hi');" = false := by kernel_rfl

theorem excluded_different : accepted "var z=new RegExp(true);assert.sameValue(other.global,false);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Object=new RegExp('a');" = false := by kernel_rfl

theorem excluded_self : accepted "var z=new RegExp(z);var z;" = false := by kernel_rfl

theorem excluded_global : accepted "var z=new RegExp(Native);" = false := by kernel_rfl

theorem excluded_inherited : accepted "var z=new RegExp({}.toString);" = false := by kernel_rfl

theorem excluded_hook : accepted "var z=new RegExp({[Symbol.match](){}});" = false := by kernel_rfl

theorem excluded_computed : accepted "var z=new RegExp({[name](){}});" = false := by kernel_rfl

theorem excluded_unknown : accepted "var z=new RegExp('z');assert.sameValue(z.custom,undefined);" = false := by kernel_rfl

theorem excluded_name : accepted "var z=new RegExp(p);var q;" = false := by kernel_rfl

theorem excluded_late : accepted "var z=new RegExp(p);var p=false;" = false := by kernel_rfl

theorem excluded_extra : accepted "var z=new RegExp('x');touch();" = false := by kernel_rfl

theorem excluded_newline : accepted "var z=new RegExp(function(){return\r\n'hi';}());" = false := by kernel_rfl

end JsProof.Test262.RegExpBuilt.Boundary

#print axioms JsProof.Test262.RegExpBuilt.Boundary.excluded_render
#print axioms JsProof.Test262.RegExpBuilt.Boundary.excluded_different
#print axioms JsProof.Test262.RegExpBuilt.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpBuilt.Boundary.excluded_self
#print axioms JsProof.Test262.RegExpBuilt.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpBuilt.Boundary.excluded_inherited
#print axioms JsProof.Test262.RegExpBuilt.Boundary.excluded_hook
#print axioms JsProof.Test262.RegExpBuilt.Boundary.excluded_computed
#print axioms JsProof.Test262.RegExpBuilt.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpBuilt.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpBuilt.Boundary.excluded_late
#print axioms JsProof.Test262.RegExpBuilt.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpBuilt.Boundary.excluded_newline
