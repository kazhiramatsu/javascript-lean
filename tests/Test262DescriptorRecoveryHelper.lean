import Test262DescriptorRecovery
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorRecovery.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorRecovery.parse ts
  return DescriptorRecovery.check m helper p

theorem shrink : checked .both true r#"var a=[1,2,3,4]; try{Object.defineProperty(a,'1',{configurable:false}); Object.defineProperties(a,{length:{value:0,writable:false}}); throw new Test262Error('missing');}catch(err){assert(err instanceof TypeError);} verifyProperty(a,'length',{value:2,writable:false}); assert.sameValue(a[1],2);"# = some true := by kernel_rfl
theorem before_marker : checked .both true r#"var box=[]; function fetch(){return 7;} function save(v){box.memo=v;} Object.defineProperty(box,'3',{get:fetch,set:save}); try{Object.defineProperties(box,{'3':{get:undefined}});}catch(err){verifyEqualTo(box,'3',fetch()); verifyWritable(box,'3','memo'); if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err.name);}} verifyProperty(box,'3',{configurable:false});"# = some true := by kernel_rfl
theorem arguments_index : checked .both true r#"var box; (function capture(a,b){box=arguments;}(1,2)); function read(){return 7;} Object.defineProperty(box,'1',{get:read,configurable:false}); try{Object.defineProperties(box,{'1':{configurable:true}}); throw new Test262Error('passed');}catch(err){verifyEqualTo(box,'1',read()); if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}} verifyProperty(box,'1',{enumerable:true,configurable:false});"# = some true := by kernel_rfl
theorem state : checked .both true r#"var box={}; var status=false; Object.defineProperty(box,'x',{value:7}); try{Object.defineProperty(box,'x',{value:1});}catch(err){status=err instanceof TypeError; verifyEqualTo(box,'x',7);} try{Object.defineProperty(box,'x',{writable:true});}catch(err){if(!status){throw new Test262Error('wrong '+status);} verifyEqualTo(box,'x',7); assert(err instanceof TypeError);}"# = some true := by kernel_rfl
theorem mode_switch : checked .both true r#"var o=(function(){return arguments;}()); var getter=function(){return 6;}; Object.defineProperty(o,'field',{get:getter}); var first=Object.getOwnPropertyDescriptor(o,'field'); try{Object.defineProperty(o,'field',{value:5});}catch(e){var last=Object.getOwnPropertyDescriptor(o,'field'); if(!first.hasOwnProperty('get')){throw new Test262Error('lost '+first.hasOwnProperty('get'));} if(last.hasOwnProperty('value')){throw new Test262Error('wrong '+!last.hasOwnProperty('value'));} verifyEqualTo(o,'field',getter()); assert(e instanceof TypeError);}"# = some true := by kernel_rfl
theorem earlier_key : checked .both true r#"var o={}; Object.defineProperty(o,'lock',{value:1}); try{Object.defineProperties(o,{first:{value:2},lock:{value:3},last:{value:4}}); throw new Test262Error('missed');}catch(e){assert(e instanceof TypeError); verifyEqualTo(o,'first',2); assert(!o.hasOwnProperty('last'));}"# = some true := by kernel_rfl
theorem argument_setter : checked .both true r#"var a=(function(){return arguments;}()); a.log='old'; var g=function(){return a.log;}; var s=function(v){a.log=v;}; Object.defineProperty(a,'0',{get:g,set:s}); var caught=false; try{Object.defineProperty(a,'0',{get:function(){return 1;}});}catch(err){caught=err instanceof TypeError;verifyEqualTo(a,'0',g());verifyWritable(a,'0','log');} verifyProperty(a,'0',{enumerable:false}); try{Object.defineProperties(a,{'0':{set:function(v){a.other=v;}}});}catch(err){if(!caught){throw new Test262Error('bad '+caught);} verifyWritable(a,'0','log'); if(!(err instanceof TypeError)){throw new Test262Error('wrong '+err);}} verifyEqualTo(a,'log','old');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorRecovery.Helper.shrink
#print axioms JsProof.Test262.DescriptorRecovery.Helper.before_marker
#print axioms JsProof.Test262.DescriptorRecovery.Helper.arguments_index
#print axioms JsProof.Test262.DescriptorRecovery.Helper.state
#print axioms JsProof.Test262.DescriptorRecovery.Helper.mode_switch
#print axioms JsProof.Test262.DescriptorRecovery.Helper.earlier_key
#print axioms JsProof.Test262.DescriptorRecovery.Helper.argument_setter
end JsProof.Test262.DescriptorRecovery.Helper
