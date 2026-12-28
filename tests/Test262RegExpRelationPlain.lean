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

theorem plain_boolean : checked r#"var item={constructor:RegExp};item[Symbol.match]=true;assert.sameValue(RegExp(item),item,"identity");"# = some true := by kernel_rfl

theorem plain_mixed : checked r#"var item={constructor:RegExp};item[Symbol.match]='0';assert.sameValue(RegExp(item),item,"identity");item[Symbol.match]=[];assert.sameValue(RegExp(item),item,"identity");item[Symbol.match]=46;assert.sameValue(RegExp(item),item,"identity");"# = some true := by kernel_rfl

theorem plain_symbol : checked r#"var item={constructor:RegExp};item[Symbol.match]=Symbol()
assert.sameValue(RegExp(item),item,"identity");item[Symbol.match]=Symbol();assert.sameValue(RegExp(item),item,"identity");"# = some true := by kernel_rfl

theorem plain_function : checked r#"var item={constructor:RegExp};item[Symbol.match]=RegExp;assert.sameValue(RegExp(item),item,"identity");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpRelation.Controls

#print axioms JsProof.Test262.RegExpRelation.Controls.plain_boolean
#print axioms JsProof.Test262.RegExpRelation.Controls.plain_mixed
#print axioms JsProof.Test262.RegExpRelation.Controls.plain_symbol
#print axioms JsProof.Test262.RegExpRelation.Controls.plain_function
