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

theorem bad_identity : checked r#"var a=/k/i;var b=RegExp(a);a.probe=5;assert.sameValue(b.probe,3);"# = some false := by kernel_rfl

theorem bad_name : checked r#"var a=/k/i;var b=RegExp(a,undefined);a.probe=5;assert.sameValue(b.probe,0);"# = some false := by kernel_rfl

theorem bad_hoist : checked r#"var a=/k/i;var b=RegExp(a,later);a.probe=5;assert.sameValue(b.probe,6);var later;"# = some false := by kernel_rfl

theorem bad_immediate : checked r#"var a=/k/i;var b=RegExp(a,function(){}());a.probe=5;assert.sameValue(b.probe,4);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpIdentity.Controls

#print axioms JsProof.Test262.RegExpIdentity.Controls.bad_identity
#print axioms JsProof.Test262.RegExpIdentity.Controls.bad_name
#print axioms JsProof.Test262.RegExpIdentity.Controls.bad_hoist
#print axioms JsProof.Test262.RegExpIdentity.Controls.bad_immediate
