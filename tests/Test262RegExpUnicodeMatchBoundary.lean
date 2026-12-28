import Test262RegExpUnicodeMatch
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUnicodeMatch.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_legacy : accepted "var parts=/^|\\uDE01/g[Symbol.match]('\\uD83D\\uDE01Z');assert(Array.isArray(parts));assert.sameValue(parts.length,1);assert.sameValue(parts[0],'');" = false := by kernel_rfl

theorem excluded_confused : accepted "assert.sameValue(/x/v[Symbol.match]('\\uD83D\\uDE01x'),2);" = false := by kernel_rfl

theorem excluded_shadowed : accepted "var Array=/a(.)(.)/u[Symbol.match]('ya\\uD83D\\uDE01z');assert(Array.isArray(Array));assert.sameValue(Array.length,3);assert.sameValue(Array.index,1);assert.sameValue(Array.input,'ya\\uD83D\\uDE01z');assert.sameValue(Array[0],'a\\uD83D\\uDE01z');assert.sameValue(Array[1],'\\uD83D\\uDE01');assert.sameValue(Array[2],'z');" = false := by kernel_rfl

theorem excluded_hook : accepted "var output=/^|\\uDE01/gu[Symbol.search]('\\uD83D\\uDE01a','*');assert.sameValue(output,'*\\uD83D\\uDE01a');" = false := by kernel_rfl

theorem excluded_binding : accepted "var output=/^|\\uDE01/gu[Symbol.replace]('\\uD83D\\uDE01a','*');assert.sameValue(changed,'*\\uD83D\\uDE01a');" = false := by kernel_rfl

theorem excluded_extra : accepted "var parts=/^|\\uDE01/gu[Symbol.match]('\\uD83D\\uDE01Z');assert(Array.isArray(parts));assert.sameValue(parts.length,1);assert.sameValue(parts[0],'');false;" = false := by kernel_rfl

end JsProof.Test262.RegExpUnicodeMatch.Boundary

#print axioms JsProof.Test262.RegExpUnicodeMatch.Boundary.excluded_legacy
#print axioms JsProof.Test262.RegExpUnicodeMatch.Boundary.excluded_confused
#print axioms JsProof.Test262.RegExpUnicodeMatch.Boundary.excluded_shadowed
#print axioms JsProof.Test262.RegExpUnicodeMatch.Boundary.excluded_hook
#print axioms JsProof.Test262.RegExpUnicodeMatch.Boundary.excluded_binding
#print axioms JsProof.Test262.RegExpUnicodeMatch.Boundary.excluded_extra
