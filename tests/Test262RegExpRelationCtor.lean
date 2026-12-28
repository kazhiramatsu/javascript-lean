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

theorem ctor_different : checked r#"var item=/(?:)/;item.constructor=null;assert.notSameValue(RegExp(item),item,"identity");"# = some true := by kernel_rfl

theorem ctor_restore : checked r#"var item=/b/i;item.constructor=[];assert.notSameValue(RegExp(item),item,"identity");item.constructor=RegExp;assert.sameValue(RegExp(item),item,"identity");"# = some true := by kernel_rfl

theorem ctor_retained : checked r#"var item=/q/;item[Symbol.match]=false;assert.notSameValue(RegExp(item),item,"identity");item.constructor=RegExp;assert.notSameValue(RegExp(item),item,"identity");item[Symbol.match]=1;assert.sameValue(RegExp(item),item,"identity");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpRelation.Controls

#print axioms JsProof.Test262.RegExpRelation.Controls.ctor_different
#print axioms JsProof.Test262.RegExpRelation.Controls.ctor_restore
#print axioms JsProof.Test262.RegExpRelation.Controls.ctor_retained
