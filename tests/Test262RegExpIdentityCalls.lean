import Test262RegExpIdentity
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpIdentity.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem calls_omit : checked r#"var a=/k/i;var b=RegExp(a);a.probe=5;assert.sameValue(b.probe,5);"# = some true := by kernel_rfl

theorem calls_read : checked r#"var a=new RegExp;var b=RegExp(a,undefined);a.probe=5;assert.sameValue(b.probe,5);"# = some true := by kernel_rfl

theorem calls_hoist : checked r#"var a=new RegExp();var b=RegExp(a,flagArg);a.probe=5;assert.sameValue(b.probe,5);var flagArg;"# = some true := by kernel_rfl

theorem calls_void : checked r#"var a=/k/i;var b=RegExp(a,void 0);a.probe=5;assert.sameValue(b.probe,5);"# = some true := by kernel_rfl

theorem calls_immediate : checked r#"var a=RegExp('a','i');var b=RegExp(a,function(){}());a.probe=5;assert.sameValue(b.probe,5);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpIdentity.Controls

#print axioms JsProof.Test262.RegExpIdentity.Controls.calls_omit
#print axioms JsProof.Test262.RegExpIdentity.Controls.calls_read
#print axioms JsProof.Test262.RegExpIdentity.Controls.calls_hoist
#print axioms JsProof.Test262.RegExpIdentity.Controls.calls_void
#print axioms JsProof.Test262.RegExpIdentity.Controls.calls_immediate
