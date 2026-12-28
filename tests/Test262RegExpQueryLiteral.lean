import Test262RegExpQuery
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpQuery.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem literal_success : checked r#"assert.sameValue(/b/g[Symbol.search]('abb'),1);"# = some true := by kernel_rfl

theorem literal_sticky : checked r#"assert.sameValue(/a/y[Symbol.search]('ba'),-1);"# = some true := by kernel_rfl

theorem literal_empty : checked r#"assert.sameValue(/(?:)/g[Symbol.search]('!'),0);"# = some true := by kernel_rfl

theorem literal_repeat : checked r#"assert.sameValue(/a/[Symbol.search]('abc'),0);assert.sameValue(/c/[Symbol.search]('abc'),2);"# = some true := by kernel_rfl

theorem literal_coerce : checked r#"var obj={toString:function(){return 'through';}};assert.sameValue(/ou/[Symbol.search](obj),3);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpQuery.Controls

#print axioms JsProof.Test262.RegExpQuery.Controls.literal_success
#print axioms JsProof.Test262.RegExpQuery.Controls.literal_sticky
#print axioms JsProof.Test262.RegExpQuery.Controls.literal_empty
#print axioms JsProof.Test262.RegExpQuery.Controls.literal_repeat
#print axioms JsProof.Test262.RegExpQuery.Controls.literal_coerce
