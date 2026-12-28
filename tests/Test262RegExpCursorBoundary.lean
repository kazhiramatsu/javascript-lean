import Test262RegExpCursor
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCursor.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_flags : accepted "assert.sameValue(/z/yy.exec('yz'),null);" = false := by kernel_rfl

theorem excluded_unicode : accepted "assert.sameValue(/z/u.exec('yz'),null);" = false := by kernel_rfl

theorem excluded_lookaround : accepted "assert.sameValue(/(?=z)/y.exec('yz'),null);" = false := by kernel_rfl

theorem excluded_descending : accepted "assert.sameValue(/[z-a]/y.exec('yz'),null);" = false := by kernel_rfl

theorem excluded_reversed : accepted "assert.sameValue(/z{3,1}/y.exec('yz'),null);" = false := by kernel_rfl

theorem excluded_atom : accepted "assert.sameValue(/z**/y.exec('yz'),null);" = false := by kernel_rfl

theorem excluded_quantifier : accepted "assert.sameValue(/z{,2}/y.exec('yz'),null);" = false := by kernel_rfl

theorem excluded_unknown : accepted "assert.sameValue(/\\z/y.exec('yz'),null);" = false := by kernel_rfl

theorem excluded_group : accepted "assert.sameValue(/(z/y.exec('yz'),null);" = false := by kernel_rfl

theorem excluded_different_receiver : accepted "var rx=/b/y;rx.lastIndex=1;ex.exec('aac');assert.sameValue(rx.lastIndex,0);" = false := by kernel_rfl

theorem excluded_extra : accepted "var rx=/b/y;rx.lastIndex=1;rx.exec('aac');assert.sameValue(rx.lastIndex,0);rx.lastIndex=2;" = false := by kernel_rfl

theorem excluded_shadow : accepted "var rx=/(a|abc)c/y;var rx;rx.lastIndex=1;out=rx.exec('xabcc');assert(out!==null);assert.sameValue(out.length,2);assert.sameValue(out[0],'abcc');" = false := by kernel_rfl

theorem excluded_descriptor : accepted "var rx=/b/y;Object.defineProperty(rx,'lastIndex',{configurable:false});assert.throws(TypeError,function(){rx.test('za');});" = false := by kernel_rfl

theorem excluded_throw_type : accepted "var rx=/b/y;Object.defineProperty(rx,'lastIndex',{writable:false});assert.throws(Error,function(){rx.test('za');});" = false := by kernel_rfl

theorem excluded_number : accepted "var rx=/b/y;rx.lastIndex=foo;rx.exec('aac');assert.sameValue(rx.lastIndex,0);" = false := by kernel_rfl

end JsProof.Test262.RegExpCursor.Boundary

#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_unicode
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_lookaround
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_descending
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_reversed
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_atom
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_quantifier
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_group
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_different_receiver
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_descriptor
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_throw_type
#print axioms JsProof.Test262.RegExpCursor.Boundary.excluded_number
