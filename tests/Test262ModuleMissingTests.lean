import Test262ModuleMissing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace JsProof.Test262.ModuleMissing.Control
open Modules (File)

def root (wanted : String) :=
  "asyncTest(async()=>{globalThis.evaluated=false;try{await import('./begin.js');}" ++
  "catch{assert.sameValue(globalThis.evaluated," ++ wanted ++ ");return;}throw new Error('ok');})"

def graph (x : String) (wanted := "false") (mode := "defer ") : List File :=
  [⟨"./outer.js",root wanted⟩,
   ⟨"./begin.js","import " ++ mode ++ "* as child from './dep.js';globalThis.evaluated=true;"⟩,
   ⟨"./dep.js","import '" ++ x ++ "';"⟩]

theorem positive : check (graph "./absent.js") = true := by kernel_rfl
theorem self : check (graph "./dep.js") = false := by kernel_rfl
theorem cycle : check (graph "./begin.js") = false := by kernel_rfl
theorem available : check (graph "./outer.js") = false := by kernel_rfl
theorem changed : check (graph "./absent.js" "true") = false := by kernel_rfl
theorem eager : check (graph "./absent.js" "false" "") = false := by kernel_rfl
theorem outOfFuel : absent [] 0 [] ["./not-there.js"] = none := rfl
theorem actualMiss : absent [] 1 [] ["./not-there.js"] = some "./not-there.js" := rfl

end JsProof.Test262.ModuleMissing.Control

#print axioms JsProof.Test262.ModuleMissing.witness
#print axioms JsProof.Test262.ModuleMissing.Missing.lookup
#print axioms JsProof.Test262.ModuleMissing.Missing.noLoad
#print axioms JsProof.Test262.ModuleMissing.Missing.noLink
#print axioms JsProof.Test262.ModuleMissing.unchanged
#print axioms JsProof.Test262.ModuleMissing.Read.decoded
#print axioms JsProof.Test262.ModuleMissing.sound
#print axioms JsProof.Test262.ModuleMissing.Verified.returns
#print axioms JsProof.Test262.ModuleMissing.Control.positive
#print axioms JsProof.Test262.ModuleMissing.Control.self
#print axioms JsProof.Test262.ModuleMissing.Control.cycle
#print axioms JsProof.Test262.ModuleMissing.Control.available
#print axioms JsProof.Test262.ModuleMissing.Control.changed
#print axioms JsProof.Test262.ModuleMissing.Control.eager
#print axioms JsProof.Test262.ModuleMissing.Control.outOfFuel
#print axioms JsProof.Test262.ModuleMissing.Control.actualMiss
