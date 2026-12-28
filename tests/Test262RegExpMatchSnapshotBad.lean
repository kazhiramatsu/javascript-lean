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

theorem bad_rewind : checked r#"var rx=/\w/g;rx.lastIndex={valueOf(){return 2;}};var input='#ab';var seq=rx[Symbol.matchAll](input);rx.lastIndex=3;assert.compareIterator(seq,[matchValidator(['a'],1,input),matchValidator(['b'],2,input)]);"# = some false := by kernel_rfl

theorem bad_count : checked r#"var hits=0;var saved;var rx=/\d/u;rx.constructor={[Symbol.species]:function(){hits++;saved=arguments;return /\w/g;}};var input='h9';var seq=rx[Symbol.matchAll](input);assert.sameValue(hits,2);assert.sameValue(saved.length,2);assert.sameValue(saved[0],rx);assert.sameValue(saved[1],'u');assert.compareIterator(seq,[matchValidator(['h'],0,input),]);"# = some false := by kernel_rfl

theorem bad_flags : checked r#"var hits=0;var saved;var rx=/\d/u;rx.constructor={[Symbol.species]:function(){hits++;saved=arguments;return /\w/g;}};var input='h9';var seq=rx[Symbol.matchAll](input);assert.sameValue(hits,1);assert.sameValue(saved.length,2);assert.sameValue(saved[0],rx);assert.sameValue(saved[1],'g');assert.compareIterator(seq,[matchValidator(['h'],0,input),]);"# = some false := by kernel_rfl

theorem bad_arity : checked r#"var hits=0;var saved;var rx=/\d/u;rx.constructor={[Symbol.species]:function(){hits++;saved=arguments;return /\w/g;}};var input='h9';var seq=rx[Symbol.matchAll](input);assert.sameValue(hits,1);assert.sameValue(saved.length,1);assert.sameValue(saved[0],rx);assert.sameValue(saved[1],'u');assert.compareIterator(seq,[matchValidator(['h'],0,input),]);"# = some false := by kernel_rfl

theorem bad_match : checked r#"var hits=0;var saved;var rx=/\d/u;rx.constructor={[Symbol.species]:function(){hits++;saved=arguments;return /\w/g;}};var input='h9';var seq=rx[Symbol.matchAll](input);assert.sameValue(hits,1);assert.sameValue(saved.length,2);assert.sameValue(saved[0],rx);assert.sameValue(saved[1],'u');assert.compareIterator(seq,[matchValidator(['9'],0,input),]);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpMatchSnapshot.Controls

#print axioms JsProof.Test262.RegExpMatchSnapshot.Controls.bad_rewind
#print axioms JsProof.Test262.RegExpMatchSnapshot.Controls.bad_count
#print axioms JsProof.Test262.RegExpMatchSnapshot.Controls.bad_flags
#print axioms JsProof.Test262.RegExpMatchSnapshot.Controls.bad_arity
#print axioms JsProof.Test262.RegExpMatchSnapshot.Controls.bad_match
