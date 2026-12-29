import Test262TypedHas
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedHas
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built factories tracks)
open TypedArrayIndex (Snapshot Classified)
open Proxies
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish nat)
open TypedWindow (Roster roster)
open Assignments (ascii)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedHas.lexAll
#print axioms JsProof.Test262.TypedHas.parse
#print axioms JsProof.Test262.TypedHas.verify
#print axioms JsProof.Test262.TypedHas.independent
#print axioms JsProof.Test262.TypedHas.delegated
#print axioms JsProof.Test262.TypedHas.regular
#print axioms JsProof.Test262.TypedHas.local_hit
#print axioms JsProof.Test262.TypedHas.live
#print axioms JsProof.Test262.TypedHas.additions
#print axioms JsProof.Test262.TypedHas.from_ordinary
#print axioms JsProof.Test262.TypedHas.outside
#print axioms JsProof.Test262.TypedHas.inherits
#print axioms JsProof.Test262.TypedHas.numeric
#print axioms JsProof.Test262.TypedHas.trapped
#print axioms JsProof.Test262.TypedHas.verified
#print axioms JsProof.Test262.TypedHas.passBoth

def probeScript (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem exception : probeScript "var handler={has:function(){throw new Test262Error();}};var proxy=new Proxy(TypedArray.prototype,handler);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));Object.setPrototypeOf(sample,proxy);assert.sameValue(Reflect.has(sample,0),true);assert.sameValue(Reflect.has(sample,1),false);assert.throws(Test262Error,function(){Reflect.has(sample,\"foo\");});Object.defineProperty(sample,\"foo\",{value:42});assert.sameValue(Reflect.has(sample,\"foo\"),true);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedHas.exception

theorem inheritedButNotPresent : probeScript "TypedArray.prototype.foo=42;TypedArray.prototype[42]=true;testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));TA.prototype.bar=42;assert.sameValue(Reflect.has(sample,\"subarray\"),true);assert.sameValue(Reflect.has(sample,\"foo\"),true);assert.sameValue(Reflect.has(sample,\"bar\"),true);assert.sameValue(Reflect.has(sample,\"baz\"),false);assert.sameValue(Reflect.has(sample,\"42\"),false);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedHas.inheritedButNotPresent

theorem wrongNumericPrototype : probeScript "TypedArray.prototype.foo=42;TypedArray.prototype[42]=true;testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));TA.prototype.bar=42;assert.sameValue(Reflect.has(sample,\"subarray\"),true);assert.sameValue(Reflect.has(sample,\"foo\"),true);assert.sameValue(Reflect.has(sample,\"bar\"),true);assert.sameValue(Reflect.has(sample,\"baz\"),false);assert.sameValue(Reflect.has(sample,\"42\"),true);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedHas.wrongNumericPrototype

theorem wrongKey : probeScript "var handler={has:function(){throw new Test262Error();}};var proxy=new Proxy(TypedArray.prototype,handler);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));Object.setPrototypeOf(sample,proxy);assert.sameValue(Reflect.has(sample,0),true);assert.sameValue(Reflect.has(sample,1),false);assert.throws(Test262Error,function(){Reflect.has(sample,\"bar\");});Object.defineProperty(sample,\"foo\",{value:42});assert.sameValue(Reflect.has(sample,\"foo\"),true);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedHas.wrongKey

theorem wrongCtor : probeScript "var handler={has:function(){throw new Test262Error();}};var proxy=new Proxy(TypedArray.prototype,handler);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));Object.setPrototypeOf(sample,proxy);assert.sameValue(Reflect.has(sample,0),true);assert.sameValue(Reflect.has(sample,1),false);assert.throws(Test262Error,function(){Reflect.has(sample,\"foo\");});Object.defineProperty(sample,\"foo\",{value:42});assert.sameValue(Reflect.has(sample,\"foo\"),true);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedHas.wrongCtor
end JsProof.Test262.TypedHas
