import Test262AsyncIteratorProxy
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.AsyncIteratorProxy.appended
#print axioms JsProof.Test262.AsyncIteratorProxy.spelling_test
#print axioms JsProof.Test262.AsyncIteratorProxy.integer_case
#print axioms JsProof.Test262.AsyncIteratorProxy.length_case
#print axioms JsProof.Test262.AsyncIteratorProxy.replacement
#print axioms JsProof.Test262.AsyncIteratorProxy.lookup_get
#print axioms JsProof.Test262.AsyncIteratorProxy.forwarded_set
#print axioms JsProof.Test262.AsyncIteratorProxy.reflected
#print axioms JsProof.Test262.AsyncIteratorProxy.forwarded_define
#print axioms JsProof.Test262.AsyncIteratorProxy.live
#print axioms JsProof.Test262.AsyncIteratorProxy.ordinary
#print axioms JsProof.Test262.AsyncIteratorProxy.define_invariant
#print axioms JsProof.Test262.AsyncIteratorProxy.set_invariant
#print axioms JsProof.Test262.AsyncIteratorProxy.initialized
#print axioms JsProof.Test262.AsyncIteratorProxy.fallback
#print axioms JsProof.Test262.AsyncIteratorProxy.finalized
#print axioms JsProof.Test262.AsyncIteratorProxy.captured
#print axioms JsProof.Test262.AsyncIteratorProxy.ordered
#print axioms JsProof.Test262.AsyncIteratorProxy.launch_order
#print axioms JsProof.Test262.AsyncIteratorProxy.run_iff
#print axioms JsProof.Test262.AsyncIteratorProxy.Finished.unique
#print axioms JsProof.Test262.AsyncIteratorProxy.Finished.outcome
#print axioms JsProof.Test262.AsyncIteratorProxy.cleared
#print axioms JsProof.Test262.AsyncIteratorProxy.verify_iff
#print axioms JsProof.Test262.AsyncIteratorProxy.check_iff
#print axioms JsProof.Test262.AsyncIteratorProxy.assertions
#print axioms JsProof.Test262.AsyncIteratorProxy.splice_then_route
#print axioms JsProof.Test262.AsyncIteratorProxy.passBoth
#print axioms JsProof.Test262.AsyncIteratorProxy.lexAll
#print axioms JsProof.Test262.AsyncIteratorProxy.parse
#print axioms JsProof.Test262.AsyncIteratorProxy.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def sample (prior : String) (separator : String) :=
  "function formatPropertyName(propertyKey,objectName=\"\"){if(propertyKey!==String(Number(propertyKey)))return objectName?`${objectName}.${propertyKey}`:propertyKey;return `${objectName}[${propertyKey}]`;}\nasyncTest(async function(){const expectedCalls=[\"begin\"," ++ prior ++
  "\"set A.length\"];const actualCalls=[];function MyArray(...args){actualCalls.push(\"begin\");return" ++ separator ++
  "new Proxy(Object.create(null),{set(target,key,value){actualCalls.push(`set ${formatPropertyName(key, \"A\")}`);return Reflect.set(target,key,value);},defineProperty(target,key,descriptor){actualCalls.push(`defineProperty ${formatPropertyName(key, \"A\")}`);return Reflect.defineProperty(target,key,descriptor);}});}let result=await Array.fromAsync.call(MyArray,[]);assert.compareArray(expectedCalls,actualCalls);actualCalls.splice(0);const expectedCallsForArrayLike=[\"begin\",\"defineProperty A[0]\",\"set A.length\"];result=await Array.fromAsync.call(MyArray,{length:1,0:7});assert.compareArray(expectedCallsForArrayLike,actualCalls);});"

theorem empty_then_one : accepted (sample "" " ") = true := by kernel_rfl

theorem unrequested_definition :
    accepted (sample "\"defineProperty A.length\"," " ") = false := by kernel_rfl

theorem missing_return : accepted (sample "" "\n") = false := by kernel_rfl
end JsProof.Test262.AsyncIteratorProxy
