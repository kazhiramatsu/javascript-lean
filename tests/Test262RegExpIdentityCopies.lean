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

theorem copies_fields : checked r#"var a=/x/gmi;var b=new RegExp(a);assert.sameValue(b.source,a.source);assert.sameValue(b.global,a.global);assert.sameValue(b.multiline,a.multiline);assert.sameValue(b.ignoreCase,a.ignoreCase);assert.sameValue(b.lastIndex,a.lastIndex);"# = some true := by kernel_rfl

theorem copies_empty : checked r#"var a=new RegExp;var b=new RegExp(a,undefined);assert.sameValue(b.source,a.source);assert.sameValue(b.sticky,a.sticky);"# = some true := by kernel_rfl

theorem copies_hoist : checked r#"var a=/b/s;var b=new RegExp(a,later);assert.sameValue(b.source,a.source);assert.sameValue(b.dotAll,a.dotAll);var later;"# = some true := by kernel_rfl

theorem copies_void : checked r#"var a=/\n/y;var b=new RegExp(a,void 0);assert.sameValue(b.source,a.source);assert.sameValue(b.sticky,a.sticky);"# = some true := by kernel_rfl

theorem copies_immediate : checked r#"var a=RegExp('x|z','i');var b=new RegExp(a,(function(){})());assert.sameValue(b.source,a.source);assert.sameValue(b.ignoreCase,a.ignoreCase);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpIdentity.Controls

#print axioms JsProof.Test262.RegExpIdentity.Controls.copies_fields
#print axioms JsProof.Test262.RegExpIdentity.Controls.copies_empty
#print axioms JsProof.Test262.RegExpIdentity.Controls.copies_hoist
#print axioms JsProof.Test262.RegExpIdentity.Controls.copies_void
#print axioms JsProof.Test262.RegExpIdentity.Controls.copies_immediate
