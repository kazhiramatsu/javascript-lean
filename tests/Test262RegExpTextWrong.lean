import Test262RegExpText
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpText.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_index : checked r#"var mark=String.fromCharCode(65536);
assert.sameValue("😀\0".search(/\0/u),1);"# = some false := by kernel_rfl

theorem wrong_text : checked r#"var mark=String.fromCharCode(65536);
assert.sameValue(mark.match(/./u)[0],"0");"# = some false := by kernel_rfl

theorem wrong_exec : checked r#"var mark=String.fromCharCode(65536);
assert.sameValue(/\0/u.exec(mark)[0],"\u0001");"# = some false := by kernel_rfl

theorem wrong_type : checked r#"var mark=String.fromCharCode(65536);
assert.sameValue(/^\0$/u.test(mark),false);"# = some false := by kernel_rfl

theorem wrong_window : checked r#"var mark=String.fromCharCode(65536);
assert.sameValue("λ\x00".match(/λ\0/u)[0],mark);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpText.Controls

#print axioms JsProof.Test262.RegExpText.Controls.wrong_index
#print axioms JsProof.Test262.RegExpText.Controls.wrong_text
#print axioms JsProof.Test262.RegExpText.Controls.wrong_exec
#print axioms JsProof.Test262.RegExpText.Controls.wrong_type
#print axioms JsProof.Test262.RegExpText.Controls.wrong_window
