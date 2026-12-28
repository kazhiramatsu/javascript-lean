import Test262RegExpNumberSplit
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNumberSplit.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_flags : accepted "var sep = /\\u0034\\u0034/y; Number.prototype.split = String.prototype.split; var out = (2544.11).split(sep); assert.sameValue(typeof out, \"object\"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"25\"); assert.sameValue(out[1], \".11\");" = false := by kernel_rfl

theorem excluded_multiline : accepted "var sep = /\\u0034\n\\u0034/g; Number.prototype.split = String.prototype.split; var out = (2544.11).split(sep); assert.sameValue(typeof out, \"object\"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"25\"); assert.sameValue(out[1], \".11\");" = false := by kernel_rfl

theorem excluded_globals : accepted "var String = /\\u0034\\u0034/g; Number.prototype.split = String.prototype.split; var out = (2544.11).split(String); assert.sameValue(typeof out, \"object\"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"25\"); assert.sameValue(out[1], \".11\");" = false := by kernel_rfl

theorem excluded_same : accepted "var sep = /\\u0034\\u0034/g; Number.prototype.split = String.prototype.split; var sep = (2544.11).split(sep); assert.sameValue(typeof sep, \"object\"); assert.sameValue(sep.constructor, Array); assert.sameValue(sep.length, 2); assert.sameValue(sep[0], \"25\"); assert.sameValue(sep[1], \".11\");" = false := by kernel_rfl

theorem excluded_side : accepted "var sep = /\\u0034\\u0034/g; Number.prototype.split = String.prototype.split; var out = (a()).split(sep); assert.sameValue(typeof out, \"object\"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"25\"); assert.sameValue(out[1], \".11\");" = false := by kernel_rfl

theorem excluded_length : accepted "var sep = /\\u0034\\u0034/g; Number.prototype.split = String.prototype.split; var out = (2544.11).split(sep); assert.sameValue(typeof out, \"object\"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"25\"); assert.sameValue(out[2], \".11\");" = false := by kernel_rfl

theorem excluded_incomplete : accepted "var sep = /\\u0034\\u0034/g; Number.prototype.split = String.prototype.split; var out = (2544.11).split(sep); assert.sameValue(typeof out, \"object\"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"25\"); " = false := by kernel_rfl

theorem excluded_host : accepted "var sep = /1/; Number.prototype.split = String.prototype.split; var out = (11).split(sep, eval(\"a()\")); assert.sameValue(typeof out, \"object\"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"\"); assert.sameValue(out[1], \"\");" = false := by kernel_rfl

theorem excluded_shadow : accepted "var eval = new RegExp(\"2\"); Number.prototype.split = String.prototype.split; var out = (42.00000000000000000001234).split(eval, eval(\"\\\"1\\\"\")); assert.sameValue(typeof out, \"object\"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 1); assert.sameValue(out[0], \"4\");" = false := by kernel_rfl

theorem excluded_copy : accepted "var sep = /\\u0034\\u0034/g; Number.prototype.split = Array.prototype.split; var out = (2544.11).split(sep); assert.sameValue(typeof out, \"object\"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"25\"); assert.sameValue(out[1], \".11\");" = false := by kernel_rfl

theorem excluded_trailing : accepted "var sep = /\\u0034\\u0034/g; Number.prototype.split = String.prototype.split; var out = (2544.11).split(sep); assert.sameValue(typeof out, \"object\"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], \"25\"); assert.sameValue(out[1], \".11\"); out.x=1;" = false := by kernel_rfl

end JsProof.Test262.RegExpNumberSplit.Boundary

#print axioms JsProof.Test262.RegExpNumberSplit.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpNumberSplit.Boundary.excluded_multiline
#print axioms JsProof.Test262.RegExpNumberSplit.Boundary.excluded_globals
#print axioms JsProof.Test262.RegExpNumberSplit.Boundary.excluded_same
#print axioms JsProof.Test262.RegExpNumberSplit.Boundary.excluded_side
#print axioms JsProof.Test262.RegExpNumberSplit.Boundary.excluded_length
#print axioms JsProof.Test262.RegExpNumberSplit.Boundary.excluded_incomplete
#print axioms JsProof.Test262.RegExpNumberSplit.Boundary.excluded_host
#print axioms JsProof.Test262.RegExpNumberSplit.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpNumberSplit.Boundary.excluded_copy
#print axioms JsProof.Test262.RegExpNumberSplit.Boundary.excluded_trailing
