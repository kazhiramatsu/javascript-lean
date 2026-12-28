import Test262RegExpInvalid
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpInvalid.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem right_after_digit : checked r#"assert.throws(SyntaxError,function(){new RegExp("[8--m]");});"# = some true := by kernel_rfl

theorem right_inverted : checked r#"try{throw new Test262Error("compiled"+(new RegExp("^[^R--]$","g")));}catch(err){assert.sameValue(err instanceof SyntaxError,true);}"# = some true := by kernel_rfl

theorem right_ordered : checked r#"assert.throws(SyntaxError,function(){new RegExp("[!--z]");});"# = some false := by kernel_rfl

theorem right_trailing : checked r#"assert.throws(SyntaxError,function(){new RegExp("[x-]");});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpInvalid.Controls

example : JsProof.Objects.RegExpFault.detect ['[','a','-','-','z',']'] ['v'] = none := rfl
example : JsProof.Objects.RegExpFault.detect ['[','a','-','-','z',']'] ['u'] = none := rfl

#print axioms JsProof.Objects.RegExpFault.headRange_interval
#print axioms JsProof.Objects.RegExpFault.right_hyphen
#print axioms JsProof.Test262.RegExpInvalid.Controls.right_after_digit
#print axioms JsProof.Test262.RegExpInvalid.Controls.right_inverted
#print axioms JsProof.Test262.RegExpInvalid.Controls.right_ordered
#print axioms JsProof.Test262.RegExpInvalid.Controls.right_trailing
