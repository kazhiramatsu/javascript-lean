import Test262RegExpUnicodeExec
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUnicodeExec.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_legacy : accepted "var match=/(.)/.exec('😁');assert(match!==null);assert.sameValue(match.length,2);assert.sameValue(match[1].length,2);assert.sameValue(match[1][0],'\\uD83D');assert.sameValue(match[1][1],'\\uDE01');" = false := by kernel_rfl

theorem excluded_unsupported : accepted "var rx=/./vi;rx.exec('😁b');assert.sameValue(rx.lastIndex,2);" = false := by kernel_rfl

theorem excluded_type : accepted "var rx=/./vg;rx.test('😁b');assert.sameValue(rx.lastIndex,2);" = false := by kernel_rfl

theorem excluded_base : accepted "var rx=/./vg;other.exec('😁b');assert.sameValue(rx.lastIndex,2);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var rx=/./uy;var rx='x\\uD83D\\uDE01';rx.lastIndex=1;var found=rx.exec(rx);assert.sameValue(found[0],'\\uD83D\\uDE01');assert.sameValue(found.index,1);assert.sameValue(found.input,rx);assert.sameValue(rx.lastIndex,3);" = false := by kernel_rfl

theorem excluded_nested : accepted "var match=/(.)/u.exec('😁');assert(match!==null);assert.sameValue(match.length,2);assert.sameValue(match[1].length,2);assert.sameValue(match[1][0][0],'\\uD83D');assert.sameValue(match[1][1],'\\uDE01');" = false := by kernel_rfl

theorem excluded_line : accepted "var match=\\n/(.)/u.exec('😁');assert(match!==null);assert.sameValue(match.length,2);assert.sameValue(match[1].length,2);assert.sameValue(match[1][0],'\\uD83D');assert.sameValue(match[1][1],'\\uDE01');" = false := by kernel_rfl

theorem excluded_tail : accepted "assert.sameValue(/\\uDE01/u.exec('a\\uD83D\\uDE01'),null);true;" = false := by kernel_rfl

end JsProof.Test262.RegExpUnicodeExec.Boundary

#print axioms JsProof.Test262.RegExpUnicodeExec.Boundary.excluded_legacy
#print axioms JsProof.Test262.RegExpUnicodeExec.Boundary.excluded_unsupported
#print axioms JsProof.Test262.RegExpUnicodeExec.Boundary.excluded_type
#print axioms JsProof.Test262.RegExpUnicodeExec.Boundary.excluded_base
#print axioms JsProof.Test262.RegExpUnicodeExec.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpUnicodeExec.Boundary.excluded_nested
#print axioms JsProof.Test262.RegExpUnicodeExec.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpUnicodeExec.Boundary.excluded_tail
