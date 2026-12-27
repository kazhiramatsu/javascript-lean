import Test262RegExpMatchIterator
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpMatchIterator.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_index : checked r#"var rx=/\w/g;rx.constructor=undefined;var source='x+4';assert.compareIterator(rx[Symbol.matchAll](source),[matchValidator(['x'],1,source),matchValidator(['4'],2,source)]);"# = some false := by kernel_rfl

theorem bad_missing : checked r#"var rx=/\w/;Object.defineProperty(rx,'flags',{value:'g'});var source='x+4';assert.compareIterator(rx[Symbol.matchAll](source),[matchValidator(['x'],0,source)]);"# = some false := by kernel_rfl

theorem bad_extra : checked r#"var source='x+4';var input={toString(){return source;}};var rx=/\w/g;assert.compareIterator(rx[Symbol.matchAll](input),[matchValidator(['x'],0,source),matchValidator(['4'],2,source),matchValidator(['x'],3,source)]);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpMatchIterator.Controls

#print axioms JsProof.Test262.RegExpMatchIterator.Controls.bad_index
#print axioms JsProof.Test262.RegExpMatchIterator.Controls.bad_missing
#print axioms JsProof.Test262.RegExpMatchIterator.Controls.bad_extra
