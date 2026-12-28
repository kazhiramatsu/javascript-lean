import Test262RegExpMatchSnapshot
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMatchSnapshot.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var hits=0;var hits;var rx=/\\d/u;rx.constructor={[Symbol.species]:function(){hits++;saved=arguments;return /\\w/g;}};var input='h9';var seq=rx[Symbol.matchAll](input);assert.sameValue(hits,1);assert.sameValue(saved.length,2);assert.sameValue(saved[0],rx);assert.sameValue(saved[1],'u');assert.compareIterator(seq,[matchValidator(['h'],0,input),]);" = false := by kernel_rfl

theorem excluded_asi : accepted "var hits=0;var saved;var rx=/\\d/u;rx.constructor={[Symbol.species]:function(){hits\n++;saved=arguments;return /\\w/g;}};var input='h9';var seq=rx[Symbol.matchAll](input);assert.sameValue(hits,1);assert.sameValue(saved.length,2);assert.sameValue(saved[0],rx);assert.sameValue(saved[1],'u');assert.compareIterator(seq,[matchValidator(['h'],0,input),]);" = false := by kernel_rfl

theorem excluded_closure : accepted "var hits=0;var saved;var rx=/\\d/u;rx.constructor={[Symbol.species]:function(){hits++;saved=rx;return /\\w/g;}};var input='h9';var seq=rx[Symbol.matchAll](input);assert.sameValue(hits,1);assert.sameValue(saved.length,2);assert.sameValue(saved[0],rx);assert.sameValue(saved[1],'u');assert.compareIterator(seq,[matchValidator(['h'],0,input),]);" = false := by kernel_rfl

theorem excluded_species : accepted "var hits=0;var saved;var rx=/\\d/u;rx.constructor={[Symbol.match]:function(){hits++;saved=arguments;return /\\w/g;}};var input='h9';var seq=rx[Symbol.matchAll](input);assert.sameValue(hits,1);assert.sameValue(saved.length,2);assert.sameValue(saved[0],rx);assert.sameValue(saved[1],'u');assert.compareIterator(seq,[matchValidator(['h'],0,input),]);" = false := by kernel_rfl

theorem excluded_iterator : accepted "var rx=/\\w/g;rx.lastIndex={valueOf(){return 1;}};var input='#ab';var seq=rx[Symbol.matchAll](input);rx.lastIndex=3;assert.compareIterator(rx,[matchValidator(['a'],1,input),matchValidator(['b'],2,input)]);" = false := by kernel_rfl

theorem excluded_reset : accepted "var rx=/\\w/g;rx.lastIndex={valueOf(){return 1;}};var input='#ab';var seq=rx[Symbol.matchAll](input);seq.lastIndex=3;assert.compareIterator(seq,[matchValidator(['a'],1,input),matchValidator(['b'],2,input)]);" = false := by kernel_rfl

theorem excluded_suffix : accepted "var hits=0;var saved;var rx=/\\d/u;rx.constructor={[Symbol.species]:function(){hits++;saved=arguments;return /\\w/g;}};var input='h9';var seq=rx[Symbol.matchAll](input);assert.sameValue(hits,1);assert.sameValue(saved.length,2);assert.sameValue(saved[0],rx);assert.sameValue(saved[1],'u');assert.compareIterator(seq,[matchValidator(['h'],0,input),]);hits++;" = false := by kernel_rfl

end JsProof.Test262.RegExpMatchSnapshot.Boundary

#print axioms JsProof.Test262.RegExpMatchSnapshot.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpMatchSnapshot.Boundary.excluded_asi
#print axioms JsProof.Test262.RegExpMatchSnapshot.Boundary.excluded_closure
#print axioms JsProof.Test262.RegExpMatchSnapshot.Boundary.excluded_species
#print axioms JsProof.Test262.RegExpMatchSnapshot.Boundary.excluded_iterator
#print axioms JsProof.Test262.RegExpMatchSnapshot.Boundary.excluded_reset
#print axioms JsProof.Test262.RegExpMatchSnapshot.Boundary.excluded_suffix
