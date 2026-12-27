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

theorem species_argument : checked r#"var hits=0;var saved;var rx=/\d/u;rx.constructor={[Symbol.species]:function(){hits++;saved=arguments;return /\w/g;}};var input='h9';var seq=rx[Symbol.matchAll](input);assert.sameValue(hits,1);assert.sameValue(saved.length,2);assert.sameValue(saved[0],rx);assert.sameValue(saved[1],'u');assert.compareIterator(seq,[matchValidator(['h'],0,input),]);"# = some true := by kernel_rfl

theorem species_plain : checked r#"var hits=0;var saved;var rx=/\d/;rx.constructor={[Symbol.species]:function(){hits++;saved=arguments;return /\w/g;}};var input='h9';var seq=rx[Symbol.matchAll](input);assert.sameValue(hits,1);assert.sameValue(saved.length,2);assert.sameValue(saved[0],rx);assert.sameValue(saved[1],'');assert.compareIterator(seq,[matchValidator(['h'],0,input),]);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpMatchSnapshot.Controls

#print axioms JsProof.Test262.RegExpMatchSnapshot.Controls.species_argument
#print axioms JsProof.Test262.RegExpMatchSnapshot.Controls.species_plain
