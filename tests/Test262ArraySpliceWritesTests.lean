import Test262Reflexivity
import Test262ArraySpliceWrites

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArraySpliceWrites.Checks
open Objects Values
open Assignments (ascii)

def standard : Ordinary :=
  ⟨ascii "W",ascii "V",ascii "Q",ascii "proto",ascii "R",ascii "W",ascii "V",
    ascii "R",ascii "Q",27,27,false⟩

def expected := [ascii "defineProperty",ascii "defineProperty",ascii "set",
  ascii "getOwnPropertyDescriptor",ascii "defineProperty"]
def probe : Trapped := ⟨11,7,expected⟩

example : verify true (.trapped probe) = true := by kernel_rfl
example : verify false (.ordinary standard) = true := by kernel_rfl
example : verify true (.ordinary standard) = false := by kernel_rfl
example : verify false (.trapped probe) = false := by kernel_rfl

example : verify true (.trapped {probe with expected := expected.reverse}) = false := by kernel_rfl
example : verify false (.ordinary {standard with owns := true}) = false := by kernel_rfl

def condition (s : String) :=
  match lexAll s with
  | .ok ts => (Read.enumeration ts).isSome
  | _ => false

def guardedReturn (s : String) :=
  match lexAll s with
  | .ok ts => (Read.proxies ts).isSome
  | _ => false

example : condition "var verifyEnumerable=false;for(var p in newArr){if(newArr.hasOwnProperty('0')&&p==='0'){verifyEnumerable=true;}}" =
    true := by kernel_rfl
example : condition "var verifyEnumerable=false;for(var p in newArr){if(newArr.hasOwnProperty('0')||p==='0'){verifyEnumerable=true;}}" =
    false := by kernel_rfl
example : guardedReturn "return/*inline*/new Proxy(new Array(len),new Proxy({},{get(t,pk,r){log.push(pk);}}));};" =
    true := by kernel_rfl
example : guardedReturn "return/*\n*/new Proxy(new Array(len),new Proxy({},{get(t,pk,r){log.push(pk);}}));};" =
    false := by kernel_rfl

#print axioms JsProof.Objects.Arrays.Forward.updated
#print axioms JsProof.Test262.ArraySpliceWrites.observed
#print axioms JsProof.Test262.ArraySpliceWrites.Ordinary.observed
#print axioms JsProof.Test262.ArraySpliceWrites.passBoth

end JsProof.Test262.ArraySpliceWrites.Checks
