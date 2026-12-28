import Test262RegExpCompileSplit
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCompileSplit.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var assert = /x/; Object.defineProperty(assert, Symbol.match, {get: function () { assert.compile(\"z\"); }}); var out = assert[Symbol.split](\"zx\"); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"\"); assert.sameValue(out[1], \"x\");" = false := by kernel_rfl

theorem excluded_capture : accepted "var rx = /x/; Object.defineProperty(rx, Symbol.match, {get: function () { a.compile(\"z\"); }}); var out = rx[Symbol.split](\"zx\"); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"\"); assert.sameValue(out[1], \"x\");" = false := by kernel_rfl

theorem excluded_selection : accepted "var rx = /x/; Object.defineProperty(rx, Symbol.split, {get: function () { rx.compile(\"z\"); }}); var out = rx[Symbol.split](\"zx\"); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"\"); assert.sameValue(out[1], \"x\");" = false := by kernel_rfl

theorem excluded_mutating : accepted "var rx = /x/; Object.defineProperty(rx, Symbol.match, {get: function () { out = rx.compile(\"z\"); }}); var out = rx[Symbol.split](\"zx\"); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"\"); assert.sameValue(out[1], \"x\");" = false := by kernel_rfl

theorem excluded_break : accepted "var rx = /x/; var bound = {valueOf: function () { rx.compile(\"z\"); return\n-1; }}; var out = rx[Symbol.split](\"zx\", bound); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"z\"); assert.sameValue(out[1], \"\");" = false := by kernel_rfl

theorem excluded_comment : accepted "var rx = /x/; var bound = {valueOf: function () { rx.compile(\"z\"); return /*\r*/ -1; }}; var out = rx[Symbol.split](\"zx\", bound); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"z\"); assert.sameValue(out[1], \"\");" = false := by kernel_rfl

theorem excluded_reference : accepted "var rx = /x/; var bound = {valueOf: function () { rx.compile(\"z\"); return -1; }}; var out = rx[Symbol.split](\"zx\", rx); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"z\"); assert.sameValue(out[1], \"\");" = false := by kernel_rfl

theorem excluded_repeat : accepted "var rx = /x/; Object.defineProperty(rx, Symbol.match, {get: function () { rx.compile(\"z\"); }}); var rx = rx[Symbol.split](\"zx\"); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"\"); assert.sameValue(out[1], \"x\");" = false := by kernel_rfl

theorem excluded_extra : accepted "var rx = /x/; var bound = {valueOf: function () { rx.compile(\"z\"); return -1; }}; var out = rx[Symbol.split](\"zx\", bound); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"z\"); assert.sameValue(out[1], \"\"); out.push(1);" = false := by kernel_rfl

end JsProof.Test262.RegExpCompileSplit.Boundary

#print axioms JsProof.Test262.RegExpCompileSplit.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCompileSplit.Boundary.excluded_capture
#print axioms JsProof.Test262.RegExpCompileSplit.Boundary.excluded_selection
#print axioms JsProof.Test262.RegExpCompileSplit.Boundary.excluded_mutating
#print axioms JsProof.Test262.RegExpCompileSplit.Boundary.excluded_break
#print axioms JsProof.Test262.RegExpCompileSplit.Boundary.excluded_comment
#print axioms JsProof.Test262.RegExpCompileSplit.Boundary.excluded_reference
#print axioms JsProof.Test262.RegExpCompileSplit.Boundary.excluded_repeat
#print axioms JsProof.Test262.RegExpCompileSplit.Boundary.excluded_extra
