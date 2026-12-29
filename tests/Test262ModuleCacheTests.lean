import Test262Reflexivity
import Test262ModuleCache

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.ModuleCache.Control
open Modules (File)

def readBack (operator answer : String) : List File := [
  ⟨"./runner.mjs","import './b.js'; const ns=await import('./b.js');" ++
    "assert.sameValue(ns.x," ++ answer ++ ");$DONE();"⟩,
  ⟨"./b.js","await true;" ++ operator⟩]

def extension (edge : String) : List File := [
  ⟨"./runner.mjs","import './parent.js'; await import('./more.js'); $DONE();"⟩,
  ⟨"./parent.js","import './a.js'"⟩,
  ⟨"./more.js","import '" ++ edge ++ "';"⟩,
  ⟨"./a.js","await 'later'; export let x=23;"⟩]

def extra : File := ⟨"./unused.js","await null;"⟩

theorem once : Pass (readBack "export let x=7;" "7") := sound (by kernel_rfl)
theorem fresh : Pass (extension "./parent.js") := sound (by kernel_rfl)
theorem deep : Pass (extension "./a.js") := sound (by kernel_rfl)
theorem missing : check (extension "./missing.js") = false := by kernel_rfl
theorem missing_export : check (readBack "" "0") = false := by kernel_rfl
theorem conflicting : check (readBack "export let x=8;" "7") = false := by kernel_rfl
theorem no_assimilation : check (readBack "export let then=4;" "4") = false := by kernel_rfl
theorem unrelated : check (extension "./a.js" ++ [extra]) = false := by kernel_rfl
theorem repeated : check (extension "./a.js" ++ [⟨"./a.js",""⟩]) = false := by kernel_rfl
theorem active_entry : check (extension "./runner.mjs") = false := by kernel_rfl
theorem no_leaks : check (readBack "export let x=7; globalThis.bad=true;" "7") = false := by kernel_rfl

end JsProof.Test262.ModuleCache.Control

#print axioms JsProof.Test262.ModuleCache.Read.bodies
#print axioms JsProof.Test262.ModuleCache.Read.decoded
#print axioms JsProof.Test262.ModuleCache.extended
#print axioms JsProof.Test262.ModuleCache.Extends.unique
#print axioms JsProof.Test262.ModuleCache.cached
#print axioms JsProof.Test262.ModuleCache.no_new_wait
#print axioms JsProof.Test262.ModuleCache.Extends.reused
#print axioms JsProof.Test262.ModuleCache.Extends.unchanged
#print axioms JsProof.Test262.ModuleCache.executed
#print axioms JsProof.Test262.ModuleCache.Executes.unique
#print axioms JsProof.Test262.ModuleCache.no_reinitialization
#print axioms JsProof.Test262.ModuleCache.delivered
#print axioms JsProof.Test262.ModuleCache.observed
#print axioms JsProof.Test262.ModuleCache.sound
#print axioms JsProof.Test262.ModuleCache.Verified.all_runs
#print axioms JsProof.Test262.ModuleCache.Verified.exactly_once
#print axioms JsProof.Test262.ModuleCache.Control.once
#print axioms JsProof.Test262.ModuleCache.Control.fresh
#print axioms JsProof.Test262.ModuleCache.Control.deep
#print axioms JsProof.Test262.ModuleCache.Control.missing
#print axioms JsProof.Test262.ModuleCache.Control.missing_export
#print axioms JsProof.Test262.ModuleCache.Control.conflicting
#print axioms JsProof.Test262.ModuleCache.Control.no_assimilation
#print axioms JsProof.Test262.ModuleCache.Control.unrelated
#print axioms JsProof.Test262.ModuleCache.Control.repeated
#print axioms JsProof.Test262.ModuleCache.Control.active_entry
#print axioms JsProof.Test262.ModuleCache.Control.no_leaks
