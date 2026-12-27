import Test262SpeciesCapture
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesCaptures.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem sign_slice_canonical : checked r#"var received; var Build=function(){received=arguments;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; items.slice(0,-0); assert.sameValue(received.length,1); assert.sameValue(received[0],0);"# = some true := by kernel_rfl

theorem sign_slice_significant : checked r#"var received; var Build=function(){received=arguments;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; items.slice(0,-0); assert.sameValue(received.length,1); assert.sameValue(received[0],-0);"# = some false := by kernel_rfl

theorem sign_slice_start : checked r#"var received; var Build=function(){received=arguments;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; items.slice(-0); assert.sameValue(received.length,1); assert.sameValue(received[0],4);"# = some true := by kernel_rfl

theorem sign_slice_absolute : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.slice(-0,2); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);"# = some true := by kernel_rfl

theorem sign_slice_opposite : checked r#"var received; var Build=function(){received=arguments;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; items.slice(-0,2); assert.sameValue(received.length,1); assert.sameValue(received[0],-2);"# = some false := by kernel_rfl

theorem sign_slice_full_zero : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.slice(-0,-0); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],0); assert.sameValue(answer,original);"# = some true := by kernel_rfl

theorem sign_slice_wrong_signed_return : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.slice(-0,-0); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],-0); assert.sameValue(answer,original);"# = some false := by kernel_rfl

theorem sign_splice_canonical : checked r#"var received; var Build=function(){received=arguments;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; items.splice(0,-0); assert.sameValue(received.length,1); assert.sameValue(received[0],0);"# = some true := by kernel_rfl

theorem sign_splice_significant : checked r#"var received; var Build=function(){received=arguments;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; items.splice(0,-0); assert.sameValue(received.length,1); assert.sameValue(received[0],-0);"# = some false := by kernel_rfl

theorem sign_splice_start : checked r#"var received; var Build=function(){received=arguments;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; items.splice(-0); assert.sameValue(received.length,1); assert.sameValue(received[0],4);"# = some true := by kernel_rfl

theorem sign_splice_absolute : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.splice(-0,2); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],2); assert.sameValue(answer,original);"# = some true := by kernel_rfl

theorem sign_splice_opposite : checked r#"var received; var Build=function(){received=arguments;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; items.splice(-0,2); assert.sameValue(received.length,1); assert.sameValue(received[0],-2);"# = some false := by kernel_rfl

theorem sign_splice_full_zero : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.splice(-0,-0); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],0); assert.sameValue(answer,original);"# = some true := by kernel_rfl

theorem sign_splice_wrong_signed_return : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.splice(-0,-0); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],-0); assert.sameValue(answer,original);"# = some false := by kernel_rfl

end JsProof.Test262.SpeciesCaptures.Controls

#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_slice_canonical
#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_slice_significant
#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_slice_start
#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_slice_absolute
#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_slice_opposite
#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_slice_full_zero
#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_slice_wrong_signed_return
#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_splice_canonical
#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_splice_significant
#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_splice_start
#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_splice_absolute
#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_splice_opposite
#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_splice_full_zero
#print axioms JsProof.Test262.SpeciesCaptures.Controls.sign_splice_wrong_signed_return
