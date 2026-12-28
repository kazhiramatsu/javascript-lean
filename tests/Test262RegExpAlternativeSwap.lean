import Test262RegExpAlternative
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpAlternative.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem swap_left : checked r#"assert.sameValue("yx".replace(/(?<side>x)|(?<side>y)/,"$<side>/$1/$2"),"y//yx");"# = some true := by kernel_rfl

theorem swap_right : checked r#"assert.sameValue("xy".replace(/(?<side>x)|(?<side>y)/,"$<side>/$1/$2"),"x/x/y");"# = some true := by kernel_rfl

theorem swap_all : checked r#"assert.sameValue("xy_yx".replaceAll(/(?<side>x)|(?<side>y)/g,"$2:$1"),":xy:_y::x");"# = some true := by kernel_rfl

theorem swap_duplicate : checked r#"assert.sameValue("y-x".replaceAll(/(?<side>x)|(?<side>y)/gu,"[$<side>]"),"[y]-[x]");"# = some true := by kernel_rfl

theorem swap_distinct : checked r#"assert.sameValue("ab".replace(/(?<a>a)|(?<b>b)/g,"$<a>!$<b>"),"a!!b");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpAlternative.Controls

#print axioms JsProof.Test262.RegExpAlternative.Controls.swap_left
#print axioms JsProof.Test262.RegExpAlternative.Controls.swap_right
#print axioms JsProof.Test262.RegExpAlternative.Controls.swap_all
#print axioms JsProof.Test262.RegExpAlternative.Controls.swap_duplicate
#print axioms JsProof.Test262.RegExpAlternative.Controls.swap_distinct
