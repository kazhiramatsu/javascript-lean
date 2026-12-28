import Test262RegExpSplitSpecies
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSplitSpecies.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem choose_absent : checked r#"var edge=/[_!]/;var pieces;edge.constructor=undefined;pieces=edge[Symbol.split]('p_q');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'p');assert.sameValue(pieces[1],'q');"# = some true := by kernel_rfl

theorem choose_again : checked r#"var key=function(){};var edge=/[_!]/;var pieces;edge.constructor=key;key[Symbol.species]=null;pieces=edge[Symbol.split]('p_q');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'p');assert.sameValue(pieces[1],'q');key[Symbol.species]=undefined;pieces=edge[Symbol.split]('p_q');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'p');assert.sameValue(pieces[1],'q');"# = some true := by kernel_rfl

theorem choose_borrow : checked r#"var edge={flags:''};RegExp.prototype[Symbol.split].call(edge);edge.constructor=null;assert.throws(TypeError,function(){RegExp.prototype[Symbol.split].call(edge);});"# = some true := by kernel_rfl

theorem choose_class : checked r#"var edge={flags:''};var pieces;pieces=RegExp.prototype[Symbol.split].call(edge,'AoX');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'A');assert.sameValue(pieces[1],'X');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSplitSpecies.Controls

#print axioms JsProof.Test262.RegExpSplitSpecies.Controls.choose_absent
#print axioms JsProof.Test262.RegExpSplitSpecies.Controls.choose_again
#print axioms JsProof.Test262.RegExpSplitSpecies.Controls.choose_borrow
#print axioms JsProof.Test262.RegExpSplitSpecies.Controls.choose_class
