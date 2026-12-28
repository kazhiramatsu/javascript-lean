import Test262RegExpOffset
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpOffset.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_index : accepted "var r=/(a)/g;r.lastIndex=-3;var m=r.exec('ba');assert.sameValue(m[-1],'a');assert.sameValue(r.lastIndex,2);r.lastIndex=-Infinity;m=r.test('ab');assert(!!m);assert.sameValue(r.lastIndex,1);" = false := by kernel_rfl

theorem excluded_reference : accepted "var r=/(a)/g;r.lastIndex=-3;var m=r.exec('ba');assert.sameValue(u[1],'a');assert.sameValue(r.lastIndex,2);r.lastIndex=-Infinity;m=r.test('ab');assert(!!m);assert.sameValue(r.lastIndex,1);" = false := by kernel_rfl

theorem excluded_receiver : accepted "var r=/(a)/g;r.lastIndex=-3;var m=r.exec('ba');assert.sameValue(m[1],'a');assert.sameValue(r.lastIndex,2);r.lastIndex=-Infinity;m=m.test('ab');assert(!!m);assert.sameValue(r.lastIndex,1);" = false := by kernel_rfl

theorem excluded_label : accepted "var r=/(a)/g;r.lastIndex=-3;var m=r.exec('ba');assert.sameValue(m[1],'a');assert.sameValue(r.lastIndex,2);r.lastIndex=-Infinity;u=r.test('ab');assert(!!m);assert.sameValue(r.lastIndex,1);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var r=/(a)/g;r.lastIndex=-3;var r=r.exec('ba');assert.sameValue(m[1],'a');assert.sameValue(r.lastIndex,2);r.lastIndex=-Infinity;m=r.test('ab');assert(!!m);assert.sameValue(r.lastIndex,1);" = false := by kernel_rfl

theorem excluded_extra : accepted "var r=/(a)/g;r.lastIndex=-3;var m=r.exec('ba');assert.sameValue(m[1],'a');assert.sameValue(r.lastIndex,2);r.lastIndex=-Infinity;m=r.test('ab');assert(!!m);assert.sameValue(r.lastIndex,1);m=r.test('a');" = false := by kernel_rfl

theorem excluded_write : accepted "var r=/(a)/g;other.lastIndex=-3;var m=r.exec('ba');assert.sameValue(m[1],'a');assert.sameValue(r.lastIndex,2);r.lastIndex=-Infinity;m=r.test('ab');assert(!!m);assert.sameValue(r.lastIndex,1);" = false := by kernel_rfl

theorem excluded_read : accepted "var r=/(a)/g;r.lastIndex=-3;var m=r.exec('ba');assert.sameValue(m[1],'a');assert.sameValue(m.lastIndex,2);r.lastIndex=-Infinity;m=r.test('ab');assert(!!m);assert.sameValue(r.lastIndex,1);" = false := by kernel_rfl

end JsProof.Test262.RegExpOffset.Boundary

#print axioms JsProof.Test262.RegExpOffset.Boundary.excluded_index
#print axioms JsProof.Test262.RegExpOffset.Boundary.excluded_reference
#print axioms JsProof.Test262.RegExpOffset.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpOffset.Boundary.excluded_label
#print axioms JsProof.Test262.RegExpOffset.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpOffset.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpOffset.Boundary.excluded_write
#print axioms JsProof.Test262.RegExpOffset.Boundary.excluded_read
