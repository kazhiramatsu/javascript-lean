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

theorem bad_order : checked r#"assert.sameValue("xy".replace(/(?<side>x)|(?<side>y)/g,"$<side>"),"yx");"# = some false := by kernel_rfl

theorem bad_omitted : checked r#"assert.sameValue("x".replace(/(?<side>x)|(?<side>y)/,"[$<side>]"),"[]");"# = some false := by kernel_rfl

theorem bad_index : checked r#"assert.sameValue("qq".search(/(?<key>p)|(?<key>q)/),1);"# = some false := by kernel_rfl

theorem bad_absent : checked r#"assert.sameValue("y".search(/(?<key>p)|(?<key>q)/),0);"# = some false := by kernel_rfl

theorem bad_tail : checked r#"assert.sameValue("x".replaceAll(/(?<side>x)|(?<side>y)/g,"$<side>"),"x");assert.sameValue("p".search(/(?<key>p)|(?<key>q)/u),1);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpAlternative.Controls

#print axioms JsProof.Test262.RegExpAlternative.Controls.bad_order
#print axioms JsProof.Test262.RegExpAlternative.Controls.bad_omitted
#print axioms JsProof.Test262.RegExpAlternative.Controls.bad_index
#print axioms JsProof.Test262.RegExpAlternative.Controls.bad_absent
#print axioms JsProof.Test262.RegExpAlternative.Controls.bad_tail
