import Test262RegExpPoint
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpPoint.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem atom_slash : checked r#"assert(/\//u.test("a/"));assert(/[\/]/u.test("/"));"# = some true := by kernel_rfl

theorem atom_dollars : checked r#"assert(/\$/u.test("$"));assert(!/[\$]/u.test("s"));"# = some true := by kernel_rfl

theorem atom_classes : checked r#"assert(/[\]]/u.test("]"));assert(/[\[]/u.test("["));assert(/[\\]/u.test("\\"));"# = some true := by kernel_rfl

theorem atom_hyphen : checked r#"assert(/[\-]/u.test("-"));assert(!/[\-]/u.test("_"));"# = some true := by kernel_rfl

theorem atom_range : checked r#"assert(/[\b-A]/u.test("\u0008"));assert(/[\b-A]/u.test("A"));assert(!/[\b-A]/u.test("B"));"# = some true := by kernel_rfl

theorem atom_lone : checked r#"assert(/[\uD800]/u.test("\uD800"));assert(!/[\uD800]/u.test("\uD800\uDC00"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpPoint.Controls

#print axioms JsProof.Test262.RegExpPoint.Controls.atom_slash
#print axioms JsProof.Test262.RegExpPoint.Controls.atom_dollars
#print axioms JsProof.Test262.RegExpPoint.Controls.atom_classes
#print axioms JsProof.Test262.RegExpPoint.Controls.atom_hyphen
#print axioms JsProof.Test262.RegExpPoint.Controls.atom_range
#print axioms JsProof.Test262.RegExpPoint.Controls.atom_lone
