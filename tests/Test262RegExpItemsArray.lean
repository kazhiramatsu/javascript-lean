import Test262RegExpItems
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpItems.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem array_global : checked r#"var hits=/(z)/g[Symbol.match]('zxz');assert(Array.isArray(hits));assert(!Object.prototype.hasOwnProperty.call(hits,'input'),'own input');assert.sameValue(hits.input,undefined);assert.sameValue(hits.length,2);assert.sameValue(hits[1],'z');"# = some true := by kernel_rfl

theorem array_single : checked r#"var hits=/(m)(n)?/[Symbol.match]('pm');assert(Array.isArray(hits));assert.sameValue(hits.index,1);assert.sameValue(hits.input,'pm');assert.sameValue(hits[1],'m');assert.sameValue(hits[2],undefined);"# = some true := by kernel_rfl

theorem array_sticky : checked r#"var rx=/./y;var hits;rx.lastIndex='2.6';hits=rx[Symbol.match]('xyz');assert.notSameValue(hits,null);assert.sameValue(hits[0],'z');"# = some true := by kernel_rfl

theorem array_stop : checked r#"var hits=/v/yg[Symbol.match]('vvzv');assert.sameValue(hits.length,2);"# = some true := by kernel_rfl

theorem array_empty : checked r#"var hits=/(?:)/g[Symbol.match]('p');assert(hits!==null);assert.sameValue(hits.length,2);assert.sameValue(hits[1],'');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpItems.Controls

#print axioms JsProof.Test262.RegExpItems.Controls.array_global
#print axioms JsProof.Test262.RegExpItems.Controls.array_single
#print axioms JsProof.Test262.RegExpItems.Controls.array_sticky
#print axioms JsProof.Test262.RegExpItems.Controls.array_stop
#print axioms JsProof.Test262.RegExpItems.Controls.array_empty
