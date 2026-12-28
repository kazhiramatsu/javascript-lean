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

theorem fail_user : checked r#"var edge=/p/;edge.constructor=function(){};edge.constructor[Symbol.species]=function(){throw new Test262Error('stop');};assert.throws(Test262Error,function(){edge[Symbol.split]();});"# = some true := by kernel_rfl

theorem fail_date : checked r#"var edge=/[_!]/;var pieces;edge.constructor=function(){};edge[Symbol.split]('');edge.constructor[Symbol.species]=Date.now;assert.throws(TypeError,function(){edge[Symbol.split]();});"# = some true := by kernel_rfl

theorem fail_object : checked r#"var edge=/[_!]/;var pieces;edge.constructor=function(){};edge.constructor[Symbol.species]={};assert.throws(TypeError,function(){edge[Symbol.split]();});edge.constructor[Symbol.species]=Symbol.match;assert.throws(TypeError,function(){edge[Symbol.split]();});"# = some true := by kernel_rfl

theorem fail_primitives : checked r#"var edge=/[_!]/;var pieces;edge.constructor=function(){};edge.constructor[Symbol.species]=0;assert.throws(TypeError,function(){edge[Symbol.split]();});edge.constructor[Symbol.species]=false;assert.throws(TypeError,function(){edge[Symbol.split]();});edge.constructor[Symbol.species]='';assert.throws(TypeError,function(){edge[Symbol.split]();});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSplitSpecies.Controls

#print axioms JsProof.Test262.RegExpSplitSpecies.Controls.fail_user
#print axioms JsProof.Test262.RegExpSplitSpecies.Controls.fail_date
#print axioms JsProof.Test262.RegExpSplitSpecies.Controls.fail_object
#print axioms JsProof.Test262.RegExpSplitSpecies.Controls.fail_primitives
