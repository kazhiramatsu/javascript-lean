import Test262Reflexivity
import Test262ArraySparseProxyStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArraySparseProxy.Checks
open Objects Values




open Assignments (ascii)
open Assign (indexKey)

def sample : Program :=
  ⟨⟨.flip,[(indexKey 0,.data (ascii "x")),(indexKey 1,.getter)],⟨53,true,7⟩⟩,
    ["Get:length","Has:0","Get:0","Has:9007199254740984","Delete:0","Set:9007199254740984",
     "GetOwnPropertyDescriptor:9007199254740984","DefineProperty:9007199254740984","Has:1","Get:1"].map ascii,
    [.has (indexKey 0) false,.value (indexKey 9007199254740984) (ascii "x")]⟩

theorem moved_before_throw : Passed sample := sound (by kernel_rfl)

example : verify {sample with messages:=sample.messages.reverse} = false := by kernel_rfl

example : readPiece "get(t,pk,r){traps.push(`Get:${String(pk)}`);return Reflect.get(t,pk,r);}," =
    some (.trap .read) := by kernel_rfl

example : readPiece "set(t,pk,v,r){traps.push(`Set:${String(pk)}`);return Reflect.set(t,pk,v,r);}," =
    some (.trap .write) := by kernel_rfl

example : readPiece "set(t,pk,v,r){traps.push(`Set:${String(pk)}`);return Reflect.set(t,pk,v,t);}," =
    none := by kernel_rfl

example : readPiece "get(t,pk,r){traps.push(`Get:${String(pk)}`);return\nReflect.get(t,pk,r);}," =
    none := by kernel_rfl

example : readPiece "has(t,pk){traps.push(`Has:${String(t)}`);return Reflect.has(t,pk);}," =
    none := by kernel_rfl

example : lastLine "], 'abc\\n // next');" = true := by kernel_rfl
example : lastLine "], 'abc' + attack());" = false := by kernel_rfl

#print axioms JsProof.Test262.ArraySparseProxy.Checks.moved_before_throw
#print axioms JsProof.Test262.ArraySparseProxy.Staged.passBoth
#print axioms JsProof.Objects.Proxies.ReflectWrite.same_key
#print axioms JsProof.Objects.Proxies.ReflectWrite.new_key
end JsProof.Test262.ArraySparseProxy.Checks
