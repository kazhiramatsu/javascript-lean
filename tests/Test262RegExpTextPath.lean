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

theorem path_mixed : checked r#"var mark=String.fromCharCode(65536);
assert.sameValue(/^\0$/u.exec(mark)[0],mark);
assert(/a\0$/u.test("a\x00"));
assert.sameValue("\u0000λ".match(/\0λ/u)[0],"\0λ");
assert.sameValue("😀\0".search(/\0/u),2);"# = some true := by kernel_rfl

theorem path_global : checked r#"var mark=String.fromCharCode(65536);
assert.sameValue("N\0N".match(/\0/gu)[0],mark);"# = some true := by kernel_rfl

theorem path_receiver : checked r#"var mark=String.fromCharCode(65536);
assert.sameValue(mark.search(/^.$/u),0);"# = some true := by kernel_rfl

theorem path_repeat : checked r#"var mark=String.fromCharCode(65536);
assert.sameValue(/\0{2}/u.exec("x\u0000\x00")[0],"\0\x00");"# = some true := by kernel_rfl

theorem path_bmp : checked r#"var mark=String.fromCharCode(955); assert.sameValue(mark.match(/λ/u)[0],mark);"# = some true := by kernel_rfl

theorem path_zero : checked r#"var mark=String.fromCharCode(0);assert(/^\0$/u.test(mark));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpText.Controls

#print axioms JsProof.Test262.RegExpText.Controls.path_mixed
#print axioms JsProof.Test262.RegExpText.Controls.path_global
#print axioms JsProof.Test262.RegExpText.Controls.path_receiver
#print axioms JsProof.Test262.RegExpText.Controls.path_repeat
#print axioms JsProof.Test262.RegExpText.Controls.path_bmp
#print axioms JsProof.Test262.RegExpText.Controls.path_zero
