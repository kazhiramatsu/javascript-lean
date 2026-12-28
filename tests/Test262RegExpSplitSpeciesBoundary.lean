import Test262RegExpSplitSpecies
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitSpecies.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_owner : accepted "var key=function(){};var edge=/[_!]/;var pieces;edge.constructor=key;unknown[Symbol.species]=null;pieces=edge[Symbol.split]('p_q');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'p');assert.sameValue(pieces[1],'q');key[Symbol.species]=undefined;pieces=edge[Symbol.split]('p_q');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'p');assert.sameValue(pieces[1],'q');" = false := by kernel_rfl

theorem excluded_decl : accepted "var edge=/[_!]/;edge.constructor=undefined;pieces=edge[Symbol.split]('p_q');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'p');assert.sameValue(pieces[1],'q');" = false := by kernel_rfl

theorem excluded_repeat : accepted "var key=function(){};var edge=/[_!]/;var key;edge.constructor=key;key[Symbol.species]=null;pieces=edge[Symbol.split]('p_q');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'p');assert.sameValue(pieces[1],'q');key[Symbol.species]=undefined;pieces=edge[Symbol.split]('p_q');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'p');assert.sameValue(pieces[1],'q');" = false := by kernel_rfl

theorem excluded_getter : accepted "var edge=/p/;edge.constructor=function(){};edge.constructor[Symbol.species]=()=>{throw new Test262Error('stop');};assert.throws(Test262Error,function(){edge[Symbol.split]();});" = false := by kernel_rfl

theorem excluded_target : accepted "var edge=/[_!]/;var pieces;edge.constructor=function(){};other.constructor[Symbol.species]={};assert.throws(TypeError,function(){edge[Symbol.split]();});edge.constructor[Symbol.species]=Symbol.match;assert.throws(TypeError,function(){edge[Symbol.split]();});" = false := by kernel_rfl

theorem excluded_date : accepted "var Date=/[_!]/;var pieces;Date.constructor=function(){};Date[Symbol.split]('');Date.constructor[Symbol.species]=Date.now;assert.throws(TypeError,function(){Date[Symbol.split]();});" = false := by kernel_rfl

theorem excluded_return : accepted "var edge=/p/;edge.constructor=function(){};edge.constructor[Symbol.species]=function(){return new Test262Error('stop');};assert.throws(Test262Error,function(){edge[Symbol.split]();});" = false := by kernel_rfl

theorem excluded_shadow : accepted "var key=function(){};var edge=/[_!]/;var Symbol;edge.constructor=key;key[Symbol.species]=null;Symbol=edge[Symbol.split]('p_q');assert(Array.isArray(Symbol));assert.sameValue(Symbol.length,2);assert.sameValue(Symbol[0],'p');assert.sameValue(Symbol[1],'q');key[Symbol.species]=undefined;Symbol=edge[Symbol.split]('p_q');assert(Array.isArray(Symbol));assert.sameValue(Symbol.length,2);assert.sameValue(Symbol[0],'p');assert.sameValue(Symbol[1],'q');" = false := by kernel_rfl

theorem excluded_trailing : accepted "var edge={flags:''};var pieces;pieces=RegExp.prototype[Symbol.split].call(edge,'AoX');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'A');assert.sameValue(pieces[1],'X');new Date();" = false := by kernel_rfl

end JsProof.Test262.RegExpSplitSpecies.Boundary

#print axioms JsProof.Test262.RegExpSplitSpecies.Boundary.excluded_owner
#print axioms JsProof.Test262.RegExpSplitSpecies.Boundary.excluded_decl
#print axioms JsProof.Test262.RegExpSplitSpecies.Boundary.excluded_repeat
#print axioms JsProof.Test262.RegExpSplitSpecies.Boundary.excluded_getter
#print axioms JsProof.Test262.RegExpSplitSpecies.Boundary.excluded_target
#print axioms JsProof.Test262.RegExpSplitSpecies.Boundary.excluded_date
#print axioms JsProof.Test262.RegExpSplitSpecies.Boundary.excluded_return
#print axioms JsProof.Test262.RegExpSplitSpecies.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSplitSpecies.Boundary.excluded_trailing
