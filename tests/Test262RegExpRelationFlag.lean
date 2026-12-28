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

theorem flag_disabled : checked r#"var item=/(?:)/;item[Symbol.match]=false;assert.notSameValue(RegExp(item),item,"identity");"# = some true := by kernel_rfl

theorem flag_empty : checked r#"var item=/a/gi;item[Symbol.match]='';assert.notSameValue(RegExp(item),item,"identity");item[Symbol.match]=0;assert.notSameValue(RegExp(item),item,"identity");item[Symbol.match]=null;assert.notSameValue(RegExp(item),item,"identity");"# = some true := by kernel_rfl

theorem flag_toggle : checked r#"var item=/ab/;item[Symbol.match]=false;assert.notSameValue(RegExp(item),item,"identity");item[Symbol.match]=true;assert.sameValue(RegExp(item),item,"identity");item[Symbol.match]=[];assert.sameValue(RegExp(item),item,"identity");"# = some true := by kernel_rfl

theorem flag_clone : checked r#"var item=new RegExp("a","g");item[Symbol.match]=Symbol();assert.sameValue(RegExp(item),item,"identity");item[Symbol.match]=false;assert.notSameValue(RegExp(item),item,"identity");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpRelation.Controls

#print axioms JsProof.Test262.RegExpRelation.Controls.flag_disabled
#print axioms JsProof.Test262.RegExpRelation.Controls.flag_empty
#print axioms JsProof.Test262.RegExpRelation.Controls.flag_toggle
#print axioms JsProof.Test262.RegExpRelation.Controls.flag_clone
