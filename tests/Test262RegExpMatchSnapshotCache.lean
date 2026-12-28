import Test262RegExpMatchSnapshot
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpMatchSnapshot.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem cache_rewind : checked r#"var rx=/\w/g;rx.lastIndex={valueOf(){return 1;}};var input='#ab';var seq=rx[Symbol.matchAll](input);rx.lastIndex=3;assert.compareIterator(seq,[matchValidator(['a'],1,input),matchValidator(['b'],2,input)]);"# = some true := by kernel_rfl

theorem cache_custom : checked r#"var rx=/\w/g;rx.lastIndex={valueOf(){return '0';}};var input='#ab';var seq=rx[Symbol.matchAll](input);rx.lastIndex=0;assert.compareIterator(seq,[matchValidator(['a'],1,input),matchValidator(['b'],2,input)]);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpMatchSnapshot.Controls

#print axioms JsProof.Test262.RegExpMatchSnapshot.Controls.cache_rewind
#print axioms JsProof.Test262.RegExpMatchSnapshot.Controls.cache_custom
