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

theorem bad_own : checked r#"var hits=/(m)(n)?/[Symbol.match]('pm');assert(!Object.prototype.hasOwnProperty.call(hits,'index'));"# = some false := by kernel_rfl

theorem bad_missing : checked r#"var hits=/(z)/g[Symbol.match]('zxz');assert.sameValue(hits.index,0);"# = some false := by kernel_rfl

theorem bad_item : checked r#"var hits=/(z)/g[Symbol.match]('zxz');assert.sameValue(hits[1],'x');"# = some false := by kernel_rfl

theorem bad_sticky : checked r#"var rx=/./y;var hits;rx.lastIndex='2.6';hits=rx[Symbol.match]('xyz');assert.sameValue(hits[0],'y');"# = some false := by kernel_rfl

theorem bad_skipped : checked r#"var hits=/(m)(n)?/[Symbol.match]('pm');assert.sameValue(hits[2],'');"# = some false := by kernel_rfl

theorem bad_zero : checked r#"var hits=/(z)/g[Symbol.match]('xx');assert(Array.isArray(hits));"# = some false := by kernel_rfl

theorem bad_empty : checked r#"var hits=/(?:)/g[Symbol.match]('p');assert.sameValue(hits.length,1);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpItems.Controls

#print axioms JsProof.Test262.RegExpItems.Controls.bad_own
#print axioms JsProof.Test262.RegExpItems.Controls.bad_missing
#print axioms JsProof.Test262.RegExpItems.Controls.bad_item
#print axioms JsProof.Test262.RegExpItems.Controls.bad_sticky
#print axioms JsProof.Test262.RegExpItems.Controls.bad_skipped
#print axioms JsProof.Test262.RegExpItems.Controls.bad_zero
#print axioms JsProof.Test262.RegExpItems.Controls.bad_empty
