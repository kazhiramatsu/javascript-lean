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

theorem bad_null : checked r#"var edge=/[_!]/;var pieces;edge.constructor=null;pieces=edge[Symbol.split]('p_q');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'p');assert.sameValue(pieces[1],'q');"# = some false := by kernel_rfl

theorem bad_wrong : checked r#"var edge=/p/;edge.constructor=function(){};edge.constructor[Symbol.species]=function(){throw new Test262Error('stop');};assert.throws(TypeError,function(){edge[Symbol.split]();});"# = some false := by kernel_rfl

theorem bad_caught : checked r#"var edge=/[_!]/;var pieces;edge.constructor=function(){};edge.constructor[Symbol.species]={};assert.throws(TypeError,function(){edge[Symbol.split]();});edge.constructor[Symbol.species]=null;assert.throws(TypeError,function(){edge[Symbol.split]();});"# = some false := by kernel_rfl

theorem bad_unchecked : checked r#"var edge=/[_!]/;var pieces;edge.constructor=function(){};edge[Symbol.split]('');edge.constructor[Symbol.species]=Date.now;edge[Symbol.split]();"# = some false := by kernel_rfl

theorem bad_parts : checked r#"var edge=/[_!]/;var pieces;edge.constructor=undefined;pieces=edge[Symbol.split]('p_q');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'z');assert.sameValue(pieces[1],'q');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSplitSpecies.Controls

#print axioms JsProof.Test262.RegExpSplitSpecies.Controls.bad_null
#print axioms JsProof.Test262.RegExpSplitSpecies.Controls.bad_wrong
#print axioms JsProof.Test262.RegExpSplitSpecies.Controls.bad_caught
#print axioms JsProof.Test262.RegExpSplitSpecies.Controls.bad_unchecked
#print axioms JsProof.Test262.RegExpSplitSpecies.Controls.bad_parts
