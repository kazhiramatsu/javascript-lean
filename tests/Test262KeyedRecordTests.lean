import Test262KeyedRecord
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedRecord
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Keyed.ops_supported
#print axioms JsProof.Objects.Keyed.unsupported_receiver
#print axioms JsProof.Objects.Keyed.receiver_ok
#print axioms JsProof.Objects.Keyed.non_object
#print axioms JsProof.Objects.Keyed.method_iff
#print axioms JsProof.Objects.Keyed.size_iff
#print axioms JsProof.Objects.Keyed.record_iff
#print axioms JsProof.Objects.Keyed.not_callable
#print axioms JsProof.Objects.Keyed.nan_error
#print axioms JsProof.Objects.Keyed.conversion_failed
#print axioms JsProof.Objects.Keyed.negative_error
#print axioms JsProof.Objects.Keyed.missing_has
#print axioms JsProof.Objects.Keyed.missing_keys
#print axioms JsProof.Test262.KeyedScan.postfixInc_guard
#print axioms JsProof.Test262.KeyedRecord.lexAll
#print axioms JsProof.Test262.KeyedRecord.parse
#print axioms JsProof.Test262.KeyedRecord.Program.both
#print axioms JsProof.Test262.KeyedRecord.assign_iff
#print axioms JsProof.Test262.KeyedRecord.fields_iff
#print axioms JsProof.Test262.KeyedRecord.write_iff
#print axioms JsProof.Test262.KeyedRecord.conversion_iff
#print axioms JsProof.Test262.KeyedRecord.data_iff
#print axioms JsProof.Test262.KeyedRecord.incremented
#print axioms JsProof.Test262.KeyedRecord.make_iff
#print axioms JsProof.Test262.KeyedRecord.eval_iff
#print axioms JsProof.Test262.KeyedRecord.Assigned.table
#print axioms JsProof.Test262.KeyedRecord.function_table
#print axioms JsProof.Test262.KeyedRecord.Made.table
#print axioms JsProof.Test262.KeyedRecord.locate_iff
#print axioms JsProof.Test262.KeyedRecord.alias_iff
#print axioms JsProof.Test262.KeyedRecord.call_iff
#print axioms JsProof.Test262.KeyedRecord.origin_iff
#print axioms JsProof.Test262.KeyedRecord.rejects_iff
#print axioms JsProof.Test262.KeyedRecord.Rejected.cause
#print axioms JsProof.Test262.KeyedRecord.ordered
#print axioms JsProof.Test262.KeyedRecord.inspect_iff
#print axioms JsProof.Test262.KeyedRecord.bound_iff
#print axioms JsProof.Test262.KeyedRecord.step_iff
#print axioms JsProof.Test262.KeyedRecord.steps_iff
#print axioms JsProof.Test262.KeyedRecord.run_iff
#print axioms JsProof.Test262.KeyedRecord.check_iff
#print axioms JsProof.Test262.KeyedRecord.Passed.unique
#print axioms JsProof.Test262.KeyedRecord.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem metadata : accepted "assert.sameValue(Object.isExtensible(Set.prototype.isSupersetOf),true);assert.sameValue(Object.getPrototypeOf(Set.prototype.isSupersetOf),Function.prototype);assert.sameValue(Object.prototype.toString.call(Set.prototype.isSupersetOf),\"[object Function]\");" = true :=
  by kernel_rfl

theorem invalidTag : accepted "assert.sameValue(Object.isExtensible(Set.prototype.isSupersetOf),true);assert.sameValue(Object.getPrototypeOf(Set.prototype.isSupersetOf),Function.prototype);assert.sameValue(Object.prototype.toString.call(Set.prototype.isSupersetOf),\"[object Object]\");" = false :=
  by kernel_rfl

theorem rejectAlias : accepted "let union=Set.prototype.union;const a=new Set([4,1]);assert.sameValue(typeof union,\"function\");assert.throws(TypeError,()=>union.call(new Map(),a));" = true :=
  by kernel_rfl

theorem validBoth : accepted "let union=Set.prototype.union;const a=new Set([4,1]);assert.throws(TypeError,()=>union.call(a,a));" = false :=
  by kernel_rfl

theorem recordReceiver : accepted "class MySetLike{constructor(){this.size=2;this.has=()=>{};this.keys=function* keys(){yield 4;yield 0;};}}const b=new MySetLike();const a=new Set([4,1]);assert.throws(TypeError,()=>{Set.prototype.isDisjointFrom.call(b,a);});" = true :=
  by kernel_rfl

theorem recordArgument : accepted "const a=new Set([4,1]);const b={size:2,has:()=>{},keys:function* keys(){yield 3;yield 4;},};assert.throws(TypeError,function(){a.union(b);});" = false :=
  by kernel_rfl

theorem arrayError : accepted "const a=new Set([4,1]);assert.throws(TypeError,()=>a.intersection([3,4]));" = true :=
  by kernel_rfl

theorem missingHas : accepted "const a=new Set([4,1]);const b={size:2,has:()=>{},keys:function* keys(){yield 3;yield 4;},};b.has={};assert.throws(TypeError,function(){a.union(b);});" = true :=
  by kernel_rfl

theorem missingKeys : accepted "const a=new Set([4,1]);const b={size:2,has:()=>{},keys:function* keys(){yield 3;yield 4;},};b.keys=undefined;assert.throws(TypeError,function(){a.union(b);});" = true :=
  by kernel_rfl

theorem sizeKinds : accepted "const a=new Set([4,1]);const b={size:2,has:()=>{},keys:function* keys(){yield 3;yield 4;},};b.size=undefined;assert.throws(TypeError,function(){a.union(b);});b.size=0n;assert.throws(TypeError,function(){a.union(b);});b.size=NaN;assert.throws(TypeError,function(){a.union(b);});b.size=\"string\";assert.throws(TypeError,function(){a.union(b);});" = true :=
  by kernel_rfl

theorem wrongErrorKind : accepted "const a=new Set([4,1]);const b={size:2,has:()=>{},keys:function* keys(){yield 3;yield 4;},};b.size=-4;assert.throws(TypeError,function(){a.union(b);});" = false :=
  by kernel_rfl

theorem afterError : accepted "const a=new Set([4,1]);const b={size:2,has:()=>{},keys:function* keys(){yield 3;yield 4;},};let coercionCalls=0;b.size={valueOf:function(){++coercionCalls;return NaN;},};assert.throws(TypeError,function(){a.union(b);});assert.sameValue(coercionCalls,1);" = true :=
  by kernel_rfl

theorem afterNoError : accepted "const a=new Set([4,1]);const b={size:2,has:()=>{},keys:function* keys(){yield 3;yield 4;},};let coercionCalls=0;b.size={valueOf:function(){++coercionCalls;return 2;},};assert.throws(TypeError,function(){a.union(b);});assert.sameValue(coercionCalls,1);" = false :=
  by kernel_rfl

theorem afterTwice : accepted "const a=new Set([4,1]);const b={size:2,has:()=>{},keys:function* keys(){yield 3;yield 4;},};let coercionCalls=0;b.size={valueOf:function(){++coercionCalls;return NaN;},};assert.throws(TypeError,function(){a.union(b);});assert.throws(TypeError,function(){a.union(b);});assert.sameValue(coercionCalls,2);" = true :=
  by kernel_rfl

theorem wrongCounter : accepted "const a=new Set([4,1]);const b={size:2,has:()=>{},keys:function* keys(){yield 3;yield 4;},};let coercionCalls=0;b.size={valueOf:function(){++coercionCalls;return NaN;},};assert.throws(TypeError,function(){a.union(b);});assert.sameValue(coercionCalls,0);" = false :=
  by kernel_rfl

theorem badReceiverFirst : accepted "const a=new Set([4,1]);const b={size:2,has:()=>{},keys:function* keys(){yield 3;yield 4;},};let coercionCalls=0;b.size={valueOf:function(){++coercionCalls;return NaN;},};assert.throws(TypeError,()=>Set.prototype.isSubsetOf.call(null,b));assert.sameValue(coercionCalls,0);" = true :=
  by kernel_rfl

theorem asi : accepted "const a=new Set([4,1]);const b={size:2,has:()=>{},keys:function* keys(){yield 3;yield 4;},};let coercionCalls=0;b.size={valueOf:function(){++coercionCalls;return /*\n*/NaN;},};assert.throws(TypeError,function(){a.union(b);});" = false :=
  by kernel_rfl

theorem unknownName : accepted "const a=new Set([4,1]);const b={size:2,has:()=>{},keys:function* keys(){yield 3;yield 4;},};assert.throws(TypeError,()=>s1.union(b));" = false :=
  by kernel_rfl

theorem duplicateBinding : accepted "const a=new Set([4,1]);const a=new Set([4,1]);assert.throws(TypeError,function(){a.union(b);});" = false :=
  by kernel_rfl

theorem noAssertion : accepted "const a=new Set([4,1]);const b={size:2,has:()=>{},keys:function* keys(){yield 3;yield 4;},};" = false :=
  by kernel_rfl

theorem suffix : accepted "assert.sameValue(Object.isExtensible(Set.prototype.isSupersetOf),true);assert.sameValue(Object.getPrototypeOf(Set.prototype.isSupersetOf),Function.prototype);assert.sameValue(Object.prototype.toString.call(Set.prototype.isSupersetOf),\"[object Function]\");null;" = false :=
  by kernel_rfl
end JsProof.Test262.KeyedRecord
