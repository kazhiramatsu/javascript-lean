import Test262ArrayLocked
import Test262Reflexivity

/-!
Synthetic factory cohorts and strict/sloppy controls. The last array
index is in range but the next decimal name is an ordinary property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocked
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000

#print axioms JsProof.Objects.Arrays.Locked.Outside
#print axioms JsProof.Objects.Arrays.Locked.past
#print axioms JsProof.Objects.Arrays.Locked.Outside.build
#print axioms JsProof.Objects.Arrays.Locked.literal_outside
#print axioms JsProof.Objects.Arrays.Locked.Outside.inside
#print axioms JsProof.Objects.Arrays.Locked.prohibited
#print axioms JsProof.Objects.Arrays.Locked.Outside.refused
#print axioms JsProof.Objects.Arrays.Locked.existing_writable
#print axioms JsProof.Objects.Arrays.Locked.prevented
#print axioms JsProof.Objects.Arrays.Locked.Ready.get_length
#print axioms JsProof.Objects.Arrays.Locked.Ready.misses
#print axioms JsProof.Objects.Arrays.Locked.Ready.failed
#print axioms JsProof.Objects.Arrays.Locked.Ready.assigned
#print axioms JsProof.Test262.ArrayLocked.lexAll
#print axioms JsProof.Test262.ArrayLocked.parse
#print axioms JsProof.Test262.ArrayLocked.verify
#print axioms JsProof.Test262.ArrayLocked.Proposal.valid
#print axioms JsProof.Test262.ArrayLocked.make_iff
#print axioms JsProof.Test262.ArrayLocked.prepared
#print axioms JsProof.Test262.ArrayLocked.inside_changed
#print axioms JsProof.Test262.ArrayLocked.getter_installed
#print axioms JsProof.Test262.ArrayLocked.constructed
#print axioms JsProof.Test262.ArrayLocked.converted
#print axioms JsProof.Test262.ArrayLocked.cannot_define
#print axioms JsProof.Test262.ArrayLocked.define_reports
#print axioms JsProof.Test262.ArrayLocked.refused
#print axioms JsProof.Test262.ArrayLocked.Each.all_map
#print axioms JsProof.Test262.ArrayLocked.Each.complete
#print axioms JsProof.Test262.ArrayLocked.examined
#print axioms JsProof.Test262.ArrayLocked.PerFactory.trace
#print axioms JsProof.Test262.ArrayLocked.Action.accept_iff
#print axioms JsProof.Test262.ArrayLocked.verify_iff
#print axioms JsProof.Test262.ArrayLocked.Passed.assigned
#print axioms JsProof.Test262.ArrayLocked.Passed.reflect
#print axioms JsProof.Test262.ArrayLocked.Passed.defined
#print axioms JsProof.Test262.ArrayLocked.passBoth
#print axioms JsProof.Test262.ArrayLocked.passOne

def sample (source : String) (helper : Option Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem reflect : sample "var arrayFactories=[['q',function(){return [1,,4];}]];arrayFactories.forEach(function(entry){var length=entry[1]().length;[length,length+1,4294967294].forEach(function(index){var label=entry[0]+'x'+index;var array=Object.preventExtensions(entry[1]());assert.sameValue(Reflect.set(array,index,7),false,label+'r');assert.sameValue(array.length,length,label+'y');assert.sameValue(Object.prototype.hasOwnProperty.call(array,index),false,label+'z');});});" none = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayLocked.reflect

theorem ordinary : sample "var arrayFactories=[['q',function(){return [1,,4];}]];arrayFactories.forEach(function(entry){var length=entry[1]().length;[length,length+1,4294967294].forEach(function(index){var label=entry[0]+'x'+index;var array=Object.preventExtensions(entry[1]());array[index]=7;assert.sameValue(array.length,length,label+'y');assert.sameValue(Object.prototype.hasOwnProperty.call(array,index),false,label+'z');});});" (some false) = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayLocked.ordinary

theorem strict : sample "var arrayFactories=[['q',function(){return [1,,4];}]];arrayFactories.forEach(function(entry){var length=entry[1]().length;[length,length+1,4294967294].forEach(function(index){var label=entry[0]+'x'+index;var array=Object.preventExtensions(entry[1]());assert.throws(TypeError,function(){array[index]=7;},label);assert.sameValue(array.length,length,label+'y');assert.sameValue(Object.prototype.hasOwnProperty.call(array,index),false,label+'z');});});" (some true) = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayLocked.strict

theorem outside : sample "var arrayFactories=[['q',function(){return [1,,4];}]];arrayFactories.forEach(function(entry){var length=entry[1]().length;[length,length+1,4294967295].forEach(function(index){var label=entry[0]+'x'+index;var array=Object.preventExtensions(entry[1]());assert.sameValue(Reflect.set(array,index,7),false,label+'r');assert.sameValue(array.length,length,label+'y');assert.sameValue(Object.prototype.hasOwnProperty.call(array,index),false,label+'z');});});" none = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayLocked.outside

theorem existing_cell : sample "var arrayFactories=[['q',function(){return [1,,4];}]];arrayFactories.forEach(function(entry){var length=entry[1]().length;[length,length+1,2].forEach(function(index){var label=entry[0]+'x'+index;var array=Object.preventExtensions(entry[1]());assert.sameValue(Reflect.set(array,index,7),false,label+'r');assert.sameValue(array.length,length,label+'y');assert.sameValue(Object.prototype.hasOwnProperty.call(array,index),false,label+'z');});});" none = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayLocked.existing_cell

theorem requires_strict : sample "var arrayFactories=[['q',function(){return [1,,4];}]];arrayFactories.forEach(function(entry){var length=entry[1]().length;[length,length+1,4294967294].forEach(function(index){var label=entry[0]+'x'+index;var array=Object.preventExtensions(entry[1]());array[index]=7;assert.sameValue(array.length,length,label+'y');assert.sameValue(Object.prototype.hasOwnProperty.call(array,index),false,label+'z');});});" (some true) = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayLocked.requires_strict

theorem wrong_return : sample "var arrayFactories=[['q',function(){return [1,,4];}]];arrayFactories.forEach(function(entry){var length=entry[1]().length;[length,length+1,4294967294].forEach(function(index){var label=entry[0]+'x'+index;var array=Object.preventExtensions(entry[1]());assert.sameValue(Reflect.set(array,index,7),true,label+'r');assert.sameValue(array.length,length,label+'y');assert.sameValue(Object.prototype.hasOwnProperty.call(array,index),false,label+'z');});});" none = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayLocked.wrong_return

theorem unsupported_return : sample "var arrayFactories=[['q',function(){return\n[1,,4];}]];arrayFactories.forEach(function(entry){var length=entry[1]().length;[length,length+1,4294967294].forEach(function(index){var label=entry[0]+'x'+index;var array=Object.preventExtensions(entry[1]());assert.sameValue(Reflect.set(array,index,7),false,label+'r');assert.sameValue(array.length,length,label+'y');assert.sameValue(Object.prototype.hasOwnProperty.call(array,index),false,label+'z');});});" none = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayLocked.unsupported_return

theorem descriptor : sample "var arrayFactories=[['q',function(){return Object.defineProperty([6],'0',{get:function(){return 6;}});}]];var descriptors=[['d',{get:function(){return 4;}}],['o',{}]];function check(defineFn,name){arrayFactories.forEach(function(entry){var length=entry[1]().length;[length,length+1,4294967294].forEach(function(index){descriptors.forEach(function(d){var array=Object.preventExtensions(entry[1]());var label=name+'q'+entry[0]+'r'+index+'s'+d[0]+'t';defineFn(array,index,d[1],label);assert.sameValue(array.length,length,label+'y');assert.sameValue(Object.prototype.hasOwnProperty.call(array,index),false,label+'z');});});});}check(function(array,index,desc,label){assert.sameValue(Reflect.defineProperty(array,index,desc),false,label+'r');},'r');check(function(array,index,desc,label){assert.throws(TypeError,function(){Object.defineProperty(array,index,desc);},label);},'o');" none = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayLocked.descriptor
end JsProof.Test262.ArrayLocked
