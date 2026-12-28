import Test262RegExpUnicodeSplit
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUnicodeSplit.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_two_flags : accepted "var pieces=/(.)/uv[Symbol.split]('\\uD83D\\uDE01');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'\\uD83D\\uDE01');assert.sameValue(pieces[2],'');" = false := by kernel_rfl

theorem excluded_repeated : accepted "var pieces=/(.)/uu[Symbol.split]('\\uD83D\\uDE01');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'\\uD83D\\uDE01');assert.sameValue(pieces[2],'');" = false := by kernel_rfl

theorem excluded_legacy : accepted "var pieces=/(.)/[Symbol.split]('\\uD83D\\uDE01');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'\\uD83D\\uDE01');assert.sameValue(pieces[2],'');" = false := by kernel_rfl

theorem excluded_classes : accepted "var pieces=/[.]/u[Symbol.split]('\\uD83D\\uDE01');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'\\uD83D\\uDE01');assert.sameValue(pieces[2],'');" = false := by kernel_rfl

theorem excluded_invalid : accepted "var pieces=/\\uZZZZ/u[Symbol.split]('\\uD83D\\uDE01');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'\\uD83D\\uDE01');assert.sameValue(pieces[2],'');" = false := by kernel_rfl

theorem excluded_braces : accepted "var pieces=/\\u{40}/u[Symbol.split]('\\uD83D\\uDE01');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'\\uD83D\\uDE01');assert.sameValue(pieces[2],'');" = false := by kernel_rfl

theorem excluded_guard : accepted "var pieces=/(.)/u[Symbol.split]('\\uD83D\\uDE01');assert(Array.isArray(pieces));assert.sameValue(other.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'\\uD83D\\uDE01');assert.sameValue(pieces[2],'');" = false := by kernel_rfl

theorem excluded_trailing : accepted "var pieces=/(.)/u[Symbol.split]('\\uD83D\\uDE01');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'\\uD83D\\uDE01');assert.sameValue(pieces[2],'');false;" = false := by kernel_rfl

end JsProof.Test262.RegExpUnicodeSplit.Boundary

#print axioms JsProof.Test262.RegExpUnicodeSplit.Boundary.excluded_two_flags
#print axioms JsProof.Test262.RegExpUnicodeSplit.Boundary.excluded_repeated
#print axioms JsProof.Test262.RegExpUnicodeSplit.Boundary.excluded_legacy
#print axioms JsProof.Test262.RegExpUnicodeSplit.Boundary.excluded_classes
#print axioms JsProof.Test262.RegExpUnicodeSplit.Boundary.excluded_invalid
#print axioms JsProof.Test262.RegExpUnicodeSplit.Boundary.excluded_braces
#print axioms JsProof.Test262.RegExpUnicodeSplit.Boundary.excluded_guard
#print axioms JsProof.Test262.RegExpUnicodeSplit.Boundary.excluded_trailing
