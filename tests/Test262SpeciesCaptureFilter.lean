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

theorem filter_normal : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.filter(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],0); assert.sameValue(answer,original);"# = some true := by kernel_rfl

theorem filter_minimal : checked r#"var received; var Build=function(){received=arguments;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; items.filter(function(){}); assert.sameValue(received.length,1); assert.sameValue(received[0],0);"# = some true := by kernel_rfl

theorem filter_empty : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.filter(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],0); assert.sameValue(answer,original);"# = some true := by kernel_rfl

theorem filter_comments : checked r#"var receiver,argumentsRef,computed;
/* do not erase */ var total=9;
/* do not erase */ var allocated=[];
/* do not erase */ var Factory=function(){total+=1;receiver=this;argumentsRef=arguments;return allocated;};
/* do not erase */ var source=[1,4,7,9];
/* do not erase */ source.constructor={};
/* do not erase */ source.constructor[Symbol.species]=Factory;
/* do not erase */ computed=source.filter(function(){});
/* do not erase */ assert.sameValue(total,10,'checked an observation');
/* do not erase */ assert.sameValue(Object.getPrototypeOf(receiver),Factory.prototype,'checked an observation');
/* do not erase */ assert.sameValue(argumentsRef.length,1,'checked an observation');
/* do not erase */ assert.sameValue(argumentsRef[0],0,'checked an observation');
/* do not erase */ assert.sameValue(computed,allocated,'checked an observation');"# = some true := by kernel_rfl

theorem filter_stable : checked r#"var owner,received,answer; var hits=4; var original=[]; var Build=function(){hits+=0;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.filter(function(){}); assert.sameValue(hits,4); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],0); assert.sameValue(answer,original);"# = some true := by kernel_rfl

theorem filter_wrong_count : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.filter(function(){}); assert.sameValue(hits,0); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],0); assert.sameValue(answer,original);"# = some false := by kernel_rfl

theorem filter_wrong_size : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.filter(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],1); assert.sameValue(answer,original);"# = some false := by kernel_rfl

theorem filter_wrong_length : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.filter(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,0); assert.sameValue(received[0],0); assert.sameValue(answer,original);"# = some false := by kernel_rfl

theorem filter_wrong_prototype : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.filter(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Array.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],0); assert.sameValue(answer,original);"# = some false := by kernel_rfl

theorem filter_wrong_receiver : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.filter(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],0); assert.sameValue(answer,owner);"# = some false := by kernel_rfl

theorem filter_wrong_source : checked r#"var owner,received,answer; var hits=0; var original=[]; var Build=function(){hits+=1;owner=this;received=arguments;return original;}; var items=[1,4,7,9]; items.constructor={}; items.constructor[Symbol.species]=Build; answer=items.filter(function(){}); assert.sameValue(hits,1); assert.sameValue(Object.getPrototypeOf(owner),Build.prototype); assert.sameValue(received.length,1); assert.sameValue(received[0],0); assert.sameValue(answer,items);"# = some false := by kernel_rfl

theorem filter_wrong_argument : checked r#"var received; var Build=function(){received=arguments;}; var items=[]; items.constructor={}; items.constructor[Symbol.species]=Build; items.filter(function(){}); assert.sameValue(received.length,1); assert.sameValue(received[0],-0);"# = some false := by kernel_rfl

end JsProof.Test262.SpeciesCaptures.Controls

#print axioms JsProof.Test262.SpeciesCaptures.Controls.filter_normal
#print axioms JsProof.Test262.SpeciesCaptures.Controls.filter_minimal
#print axioms JsProof.Test262.SpeciesCaptures.Controls.filter_empty
#print axioms JsProof.Test262.SpeciesCaptures.Controls.filter_comments
#print axioms JsProof.Test262.SpeciesCaptures.Controls.filter_stable
#print axioms JsProof.Test262.SpeciesCaptures.Controls.filter_wrong_count
#print axioms JsProof.Test262.SpeciesCaptures.Controls.filter_wrong_size
#print axioms JsProof.Test262.SpeciesCaptures.Controls.filter_wrong_length
#print axioms JsProof.Test262.SpeciesCaptures.Controls.filter_wrong_prototype
#print axioms JsProof.Test262.SpeciesCaptures.Controls.filter_wrong_receiver
#print axioms JsProof.Test262.SpeciesCaptures.Controls.filter_wrong_source
#print axioms JsProof.Test262.SpeciesCaptures.Controls.filter_wrong_argument
