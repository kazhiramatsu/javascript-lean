import Test262RegExpRelation
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpRelation.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_plain : checked r#"var item={constructor:RegExp};item[Symbol.match]=[];assert.notSameValue(RegExp(item),item,"identity");"# = some false := by kernel_rfl

theorem bad_branch : checked r#"var item=/a/;item[Symbol.match]=0;assert.sameValue(RegExp(item),item,"identity");"# = some false := by kernel_rfl

theorem bad_constructor : checked r#"var item=/(?:)/;item.constructor=false;assert.sameValue(RegExp(item),item,"identity");"# = some false := by kernel_rfl

theorem bad_late : checked r#"var item=/b/;item.constructor=null;assert.notSameValue(RegExp(item),item,"identity");item[Symbol.match]=true;assert.sameValue(RegExp(item),item,"identity");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpRelation.Controls

#print axioms JsProof.Test262.RegExpRelation.Controls.bad_plain
#print axioms JsProof.Test262.RegExpRelation.Controls.bad_branch
#print axioms JsProof.Test262.RegExpRelation.Controls.bad_constructor
#print axioms JsProof.Test262.RegExpRelation.Controls.bad_late
