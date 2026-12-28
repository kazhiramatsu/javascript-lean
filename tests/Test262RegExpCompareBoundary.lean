import Test262RegExpCompare
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCompare.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_comparison : accepted "var e=/ab/;assert.sameValue(e.test('abc'),e.exec('ab')!=null);" = false := by kernel_rfl

theorem excluded_spacing : accepted "var e=/ab/;assert.sameValue(e.test('abc'),e.exec('ab')! ==null);" = false := by kernel_rfl

theorem excluded_receiver : accepted "var e=/ab/;assert.sameValue(e.test('abc'),other.exec('ab')!==null);" = false := by kernel_rfl

theorem excluded_reference : accepted "var data=new Number(1.25);var e=/25|52/;assert.sameValue(e.test(data),e.exec(o)!==null,'read twice');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Array=new Number(1.25);var e=/25|52/;assert.sameValue(e.test(data),e.exec(data)!==null,'read twice');" = false := by kernel_rfl

theorem excluded_hoist : accepted "var e=/ef/;assert.sameValue(e.test(y),e.exec(y)!==null);var y=0;" = false := by kernel_rfl

theorem excluded_extra : accepted "var e=/ab/;assert.sameValue(e.test('abc'),e.exec('ab')!==null);e.test('ab');" = false := by kernel_rfl

theorem excluded_closure : accepted "var e=/^a*$/;assert.sameValue(e.test((function(){return y;})()),e.exec('a')!==null);" = false := by kernel_rfl

theorem excluded_method : accepted "var e=/ab/;assert.sameValue(e.test('abc'),e.test('ab')!==null);" = false := by kernel_rfl

end JsProof.Test262.RegExpCompare.Boundary

#print axioms JsProof.Test262.RegExpCompare.Boundary.excluded_comparison
#print axioms JsProof.Test262.RegExpCompare.Boundary.excluded_spacing
#print axioms JsProof.Test262.RegExpCompare.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpCompare.Boundary.excluded_reference
#print axioms JsProof.Test262.RegExpCompare.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCompare.Boundary.excluded_hoist
#print axioms JsProof.Test262.RegExpCompare.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpCompare.Boundary.excluded_closure
#print axioms JsProof.Test262.RegExpCompare.Boundary.excluded_method
