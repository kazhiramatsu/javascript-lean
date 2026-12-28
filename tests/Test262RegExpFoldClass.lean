import Test262RegExpFold
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpFold.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem class_upper : checked r#"var p=/(?i:\p{Lu})/u;assert(p.test("A"));assert(p.test("z"));assert(!p.test("1"));"# = some true := by kernel_rfl

theorem class_plain : checked r#"var p=/(?-i:\P{Lu})/iu;assert(!p.test("A"));assert(p.test("z"));assert(!p.test("\u212a"));"# = some true := by kernel_rfl

theorem class_order : checked r#"var u=/(?i:\P{Lu})/u;assert(u.test("A"));var v=/(?i:\P{Lu})/v;assert(!v.test("A"));assert(v.test("1"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpFold.Controls

#print axioms JsProof.Test262.RegExpFold.Controls.class_upper
#print axioms JsProof.Test262.RegExpFold.Controls.class_plain
#print axioms JsProof.Test262.RegExpFold.Controls.class_order
