import Test262KeyedGroup
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Keyed.Groups.collection
#print axioms JsProof.Objects.Keyed.Groups.property
#print axioms JsProof.Objects.Keyed.Groups.lookup_add
#print axioms JsProof.Objects.Keyed.Groups.lookup_other
#print axioms JsProof.Objects.Keyed.Groups.count_add
#print axioms JsProof.Objects.Keyed.Groups.first_seen
#print axioms JsProof.Objects.Keyed.Groups.repeat_key
#print axioms JsProof.Objects.Keyed.Groups.Valid.added
#print axioms JsProof.Objects.Keyed.Groups.process_iff
#print axioms JsProof.Objects.Keyed.Groups.tick_iff
#print axioms JsProof.Objects.Keyed.Groups.run_sound
#print axioms JsProof.Objects.Keyed.Groups.Runs.complete
#print axioms JsProof.Objects.Keyed.Groups.Runs.unique
#print axioms JsProof.Objects.Keyed.Groups.before_next
#print axioms JsProof.Objects.Keyed.Groups.nextFailure
#print axioms JsProof.Objects.Keyed.Groups.callbackFailure
#print axioms JsProof.Objects.Keyed.Groups.keyFailure
#print axioms JsProof.Objects.Keyed.Groups.noCoercion
#print axioms JsProof.Objects.Keyed.Groups.index
#print axioms JsProof.Objects.Keyed.Groups.closePreserves
#print axioms JsProof.Test262.KeyedGroup.lexAll
#print axioms JsProof.Test262.KeyedGroup.parse
#print axioms JsProof.Test262.KeyedGroup.Program.both
#print axioms JsProof.Test262.KeyedGroup.Program.helpers
#print axioms JsProof.Test262.KeyedGroup.Program.strictOnly
#print axioms JsProof.Test262.KeyedGroup.exact_source
#print axioms JsProof.Test262.KeyedGroup.error_fresh
#print axioms JsProof.Test262.KeyedGroup.close_count
#print axioms JsProof.Test262.KeyedGroup.string_next
#print axioms JsProof.Test262.KeyedGroup.array_next
#print axioms JsProof.Test262.KeyedGroup.checkedArguments
#print axioms JsProof.Test262.KeyedGroup.body_arity
#print axioms JsProof.Test262.KeyedGroup.returnThis
#print axioms JsProof.Test262.KeyedGroup.captured
#print axioms JsProof.Test262.KeyedGroup.next_throw
#print axioms JsProof.Test262.KeyedGroup.converted
#print axioms JsProof.Test262.KeyedGroup.conversion_throw

#print axioms JsProof.Test262.KeyedGroup.keyOf_back
#print axioms JsProof.Test262.KeyedGroup.placed
#print axioms JsProof.Test262.KeyedGroup.filled
#print axioms JsProof.Test262.KeyedGroup.created
#print axioms JsProof.Test262.KeyedGroup.produced
#print axioms JsProof.Test262.KeyedGroup.Filled.order
#print axioms JsProof.Test262.KeyedGroup.Filled.absent
#print axioms JsProof.Test262.KeyedGroup.Filled.valid
#print axioms JsProof.Test262.KeyedGroup.keys_sound
#print axioms JsProof.Test262.KeyedGroup.invokeMap_sound
#print axioms JsProof.Test262.KeyedGroup.members_sound
#print axioms JsProof.Test262.KeyedGroup.compare_sound
#print axioms JsProof.Test262.KeyedGroup.size_sound
#print axioms JsProof.Test262.KeyedGroup.inspect_sound
#print axioms JsProof.Test262.KeyedGroup.check_sound
#print axioms JsProof.Test262.KeyedGroup.verify_sound
#print axioms JsProof.Test262.KeyedGroup.finish_sound
#print axioms JsProof.Test262.KeyedGroup.drive_sound
#print axioms JsProof.Test262.KeyedGroup.Derived.unique
#print axioms JsProof.Test262.KeyedGroup.evaluate_sound
#print axioms JsProof.Test262.KeyedGroup.run_sound
#print axioms JsProof.Test262.KeyedGroup.accept_sound
#print axioms JsProof.Test262.KeyedGroup.unique_helper
#print axioms JsProof.Test262.KeyedGroup.strict_receiver
#print axioms JsProof.Test262.KeyedGroup.passBoth
#print axioms JsProof.Test262.KeyedGroup.passStrict

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem insertion : accepted "const original=['ab','b','cd'];const map=Map.groupBy(original,function(v){return v.length;});assert.notSameValue(original,map);assert.compareArray(Array.from(map.keys()),[2,1]);assert.compareArray(map.get(2),['ab','cd']);" Program.helpers = true :=
  by kernel_rfl

theorem ordered : accepted "var obj=Object.groupBy(['ab','b','cd'],function(v){return v.length;});assert.compareArray(Object.keys(obj),['1','2']);assert.compareArray(obj['2'],['ab','cd']);" Program.helpers = true :=
  by kernel_rfl

theorem orderMismatch : accepted "var obj=Object.groupBy(['ab','b','cd'],function(v){return v.length;});assert.compareArray(Object.keys(obj),['2','1']);assert.compareArray(obj['2'],['ab','cd']);" Program.helpers = false :=
  by kernel_rfl

theorem missingHelper : accepted "const original=['ab','b','cd'];const map=Map.groupBy(original,function(v){return v.length;});assert.notSameValue(original,map);assert.compareArray(Array.from(map.keys()),[2,1]);assert.compareArray(map.get(2),['ab','cd']);" Program.both = false :=
  by kernel_rfl

theorem receiver : accepted "let calls=0;Object.groupBy([4,8],function(){calls++;assert.sameValue(this,undefined);return 77;});assert.sameValue(calls,2);" Program.strictOnly = true :=
  by kernel_rfl

theorem wrongMode : accepted "let calls=0;Object.groupBy([4,8],function(){calls++;assert.sameValue(this,undefined);return 77;});assert.sameValue(calls,2);" Program.both = false :=
  by kernel_rfl

theorem sloppyThis : accepted "let calls=0;Object.groupBy([4,8],function(){calls++;assert.sameValue(this,null);return 77;});assert.sameValue(calls,2);" Program.strictOnly = false :=
  by kernel_rfl

theorem args : accepted "const arr=[4,9];let calls=0;Map.groupBy(arr,function(n,i){calls++;assert.sameValue(n,arr[i]);assert.sameValue(arguments.length,2);return 0;});assert.sameValue(calls,2);" Program.both = true :=
  by kernel_rfl

theorem wrongArity : accepted "const arr=[4,9];let calls=0;Map.groupBy(arr,function(n,i){calls++;assert.sameValue(n,arr[i]);assert.sameValue(arguments.length,3);return 0;});assert.sameValue(calls,2);" Program.both = false :=
  by kernel_rfl

theorem coercion : accepted "var calls=0;const stringable={toString:function(){calls++;return \"__proto__\";}};\nconst obj=Object.groupBy([stringable,stringable],function(i){return i;});assert.sameValue(calls,2);assert.compareArray(obj[\"__proto__\"],[stringable,stringable]);" Program.helpers = true :=
  by kernel_rfl

theorem neverCoerce : accepted "var calls=0;const stringable={toString:function(){calls++;return \"__proto__\";}};\nconst map=Map.groupBy([stringable,stringable],function(i){return i;});assert.sameValue(calls,0);assert.compareArray(map.get(stringable),[stringable,stringable]);" Program.helpers = true :=
  by kernel_rfl

theorem iteratorClose : accepted "var returnCalls=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:18,done:false};},return:function(){returnCalls++;return {};}};};assert.throws(Test262Error,function(){Object.groupBy(iterable,function(){return {toString(){throw new Test262Error();}};});});assert.sameValue(returnCalls,1);" Program.both = true :=
  by kernel_rfl

theorem wrongClose : accepted "var returnCalls=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:18,done:false};},return:function(){returnCalls++;return {};}};};assert.throws(Test262Error,function(){Object.groupBy(iterable,function(){return {toString(){throw new Test262Error();}};});});assert.sameValue(returnCalls,0);" Program.both = false :=
  by kernel_rfl

theorem raised : accepted "assert.throws(Test262Error,function(){const arr=[42];Map.groupBy(arr,function(){throw new Test262Error(\"cb\");});});" Program.both = true :=
  by kernel_rfl

theorem wrongException : accepted "assert.throws(TypeError,function(){const arr=[42];Map.groupBy(arr,function(){throw new Test262Error(\"cb\");});});" Program.both = false :=
  by kernel_rfl

theorem emptyMap : accepted "var map=Map.groupBy([],function(){return false;});assert.sameValue(map.size,0);assert.sameValue(map instanceof Map,true);" Program.both = true :=
  by kernel_rfl

theorem malformed : accepted "var map=Map.groupBy([],function(){return false;});assert.sameValue(map.size,0);assert.sameValue(map instanceof Map,true);junk" Program.both = false :=
  by kernel_rfl

theorem line : accepted "var map=Map.groupBy([],function(){return/*\n*/false;});assert.sameValue(map.size,0);assert.sameValue(map instanceof Map,true);" Program.both = false :=
  by kernel_rfl

theorem nullProto : accepted "const obj=Object.groupBy([0],function(){return \"z\";});assert.sameValue(Object.getPrototypeOf(obj),null);assert.sameValue(obj.hasOwnProperty,undefined);" Program.both = true :=
  by kernel_rfl

theorem astral : accepted "var obj=Object.groupBy(\"a\\uD83D\\uDE03\\uD800\",function(v){return v.length;});assert.compareArray(obj['2'],[\"\\uD83D\\uDE03\"]);assert.compareArray(obj[\"1\"],['a','\\uD800']);" Program.helpers = true :=
  by kernel_rfl

theorem signedKey : accepted "const map=Map.groupBy([-0,0],function(i){return i;});assert.compareArray(Array.from(map.keys()),[0]);assert.compareArray(map.get(-0),[-0,0]);" Program.helpers = true :=
  by kernel_rfl

theorem parity : accepted "const obj=Object.groupBy([4,9,10],function(i){return i%2===0?\"x\":\"y\";});assert.compareArray(obj.x,[4,10]);" Program.helpers = true :=
  by kernel_rfl

theorem characters : accepted "const map=Map.groupBy(\"az\",function(char){return char<\"n\"?1:2;});assert.compareArray(map.get(2),[\"z\"]);" Program.helpers = true :=
  by kernel_rfl

theorem invalid : accepted "assert.throws(TypeError,function(){Map.groupBy([],null);});assert.throws(TypeError,function(){Object.groupBy(\"q\",{});});" Program.both = true :=
  by kernel_rfl

theorem closeCallback : accepted "var returnCalls=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:18,done:false};},return:function(){returnCalls++;return {};}};};assert.throws(Test262Error,function(){Map.groupBy(iterable,function(){throw new Test262Error('early');});});assert.sameValue(returnCalls,1);" Program.both = true :=
  by kernel_rfl

theorem endlessUnknown : accepted "var returnCalls=0;var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return {value:18,done:false};},return:function(){returnCalls++;return {};}};};assert.throws(Test262Error,function(){Object.groupBy(iterable,function(){return 99;});});assert.sameValue(returnCalls,1);" Program.both = false :=
  by kernel_rfl

theorem nextFailure : accepted "const throwingIterator={[Symbol.iterator]:function(){return this;},next:function next(){throw new Test262Error(\"z\");}};assert.throws(Test262Error,function(){Object.groupBy(throwingIterator,function(){return \"y\";});});" Program.both = true :=
  by kernel_rfl
end JsProof.Test262.KeyedGroup
