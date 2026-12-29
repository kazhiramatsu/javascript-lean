import Test262ModuleIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace JsProof.Test262.ModuleIdentity.Control
open Modules (File)

def graph (op := "notSameValue") (route := "./values.js") (key := "fromBridge")
    (extra := "") (binding := "now") (body := "export const a=5;export const b=6;") :
    List File :=
  [⟨"./entry.js","import * as " ++ binding ++ " from './values.js';" ++
     "import defer * as one from './values.js';import defer * as two from './values.js';" ++
     "import {" ++ key ++ " as three} from './bridge.js';" ++
     "const four=await import.defer('" ++ route ++ "');" ++
     "assert.sameValue(one,two);assert.sameValue(one,three);" ++
     "assert.sameValue(one,four);assert." ++ op ++ "(one," ++ binding ++ ");" ++ extra⟩,
   ⟨"./bridge.js","import defer * as fromBridge from './values.js';export {fromBridge};"⟩,
   ⟨"./values.js",body⟩]

theorem ordinary : Pass (graph) := sound (by kernel_rfl)
theorem reversed : check (graph "sameValue") = false := by kernel_rfl
theorem wrongTarget : check (graph (route := "./bridge.js")) = false := by kernel_rfl
theorem missing : check (graph (key := "missing")) = false := by kernel_rfl
theorem duplicate : check (graph (binding := "two")) = false := by kernel_rfl
theorem tail : check (graph (extra := "one.a;")) = false := by kernel_rfl
theorem effect : check (graph (body := "export let a=9;a+=1;")) = false := by kernel_rfl
theorem preallocated : (empty 78 |>.get ⟨"./values.js",true⟩).1 = 78 := rfl

end JsProof.Test262.ModuleIdentity.Control

#print axioms JsProof.Test262.ModuleIdentity.initial
#print axioms JsProof.Test262.ModuleIdentity.allocated
#print axioms JsProof.Test262.ModuleIdentity.retains
#print axioms JsProof.Test262.ModuleIdentity.repeated
#print axioms JsProof.Test262.ModuleIdentity.inserted
#print axioms JsProof.Test262.ModuleIdentity.preserved
#print axioms JsProof.Test262.ModuleIdentity.same_iff
#print axioms JsProof.Test262.ModuleIdentity.distinct
#print axioms JsProof.Test262.ModuleIdentity.Read.decoded
#print axioms JsProof.Test262.ModuleIdentity.delivered
#print axioms JsProof.Test262.ModuleIdentity.no_assimilation
#print axioms JsProof.Test262.ModuleIdentity.unchanged
#print axioms JsProof.Test262.ModuleIdentity.reuse
#print axioms JsProof.Test262.ModuleIdentity.identity
#print axioms JsProof.Test262.ModuleIdentity.sound
#print axioms JsProof.Test262.ModuleIdentity.Control.ordinary
#print axioms JsProof.Test262.ModuleIdentity.Control.reversed
#print axioms JsProof.Test262.ModuleIdentity.Control.wrongTarget
#print axioms JsProof.Test262.ModuleIdentity.Control.missing
#print axioms JsProof.Test262.ModuleIdentity.Control.duplicate
#print axioms JsProof.Test262.ModuleIdentity.Control.tail
#print axioms JsProof.Test262.ModuleIdentity.Control.effect
#print axioms JsProof.Test262.ModuleIdentity.Control.preallocated
