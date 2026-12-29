import Test262Reflexivity
import Test262KeyedResume
import Test262KeyedResumeMetadata

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedResume.Checks
open Objects Values



def accepts (s : String) : Bool :=
  match lexAll s with
  | .error _ => false
  | .ok ts => (parse ts).any verify

def metadata (s : String) : Bool :=
  match KeyedResumeMetadata.lexAll s with
  | .error _ => false
  | .ok ts => (KeyedResumeMetadata.parse ts).any KeyedResumeMetadata.verify

example : accepts "var map=new Map();var iterator=map[Symbol.iterator]();map.set(4,8);var result;result=iterator.next();assert.sameValue(result.value[1],8);" = true := by kernel_rfl

example : accepts "var set=new Set([5]);var iterator=set.keys();assert.throws(TypeError,function(){iterator.next.call({});});iterator.next.call(set.values());" = true := by kernel_rfl

example : accepts "var set=new Set();var iterator=set.keys();assert.throws(TypeError,function(){iterator.next.call(iterator);});" = false := by kernel_rfl

example : accepts "var set=new Set();var iterator=set[Symbol.iterator]();var result;result=iterator.next();set.add(9);result=iterator.next();assert.sameValue(result.done,false);" = false := by kernel_rfl

example : metadata "var MapIteratorProto=Object.getPrototypeOf(new Map().entries());verifyProperty(MapIteratorProto.next,'name',{value:'next',writable:false,enumerable:false,configurable:true});" = true := by kernel_rfl

example : metadata "var SetIteratorProto=Object.getPrototypeOf(new Set().keys());assert.sameValue('Map Iterator',SetIteratorProto[Symbol.toStringTag]);verifyProperty(SetIteratorProto,Symbol.toStringTag,{writable:false,enumerable:false,configurable:true,});" = false := by kernel_rfl

example : metadata "var SetIteratorProto=Object.getPrototypeOf(new Set().entries());assert.sameValue('Set Iterator',SetIteratorProto[Symbol.toStringTag],'visible');verifyProperty(SetIteratorProto,Symbol.toStringTag,{writable:false,enumerable:false,configurable:true,});" = true := by kernel_rfl

example : accepts "var map=new Map([[8,9]]);var iterator=map[Symbol.iterator]();iterator=map.values();assert.throws(TypeError,function(){iterator.next.call(Symbol());});iterator.next.call(map.keys());" = true := by kernel_rfl

#print axioms JsProof.Test262.KeyedResume.old_next
#print axioms JsProof.Objects.Generator.resume_iff
#print axioms JsProof.Test262.KeyedResume.passBoth
#print axioms JsProof.Test262.KeyedResume.after_append
#print axioms JsProof.Test262.KeyedResume.exhausted
#print axioms JsProof.Test262.KeyedResumeMetadata.passBoth

end JsProof.Test262.KeyedResume.Checks
