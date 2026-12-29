import Test262ModuleComponent

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace JsProof.Test262.ModuleComponent.Control
open Modules (File)

def append (d : String) (v : Nat) :=
  "import '" ++ d ++ "';globalThis.evaluations.push(" ++ toString v ++ ");"

def scripts (expected := "1,2,3,4,5,6,7,8,") (key := "missing")
    (cycle := "./first.js") (target := "./member.js") (order := "[x,y]")
    (extra := "") : List File :=
  [⟨"./root.js","import {aStarted} from './init.js';const x=import('./first.js');" ++
      "await aStarted.promise;const y=import('./second.js');await Promise.all(" ++ order ++ ");" ++
      "assert.compareArray(globalThis.evaluations,[" ++ expected ++ "]);$DONE();"⟩,
   ⟨"./first.js","import {blocker,aStarted} from './init.js';" ++ append "./member.js" 2 ++
      "aStarted.resolve();await blocker.promise;globalThis.evaluations.push(4);"⟩,
   ⟨"./member.js",append cycle 1⟩,
   ⟨"./second.js","import './defer.js';" ++ append "./unlock.js" 8⟩,
   ⟨"./target.js",append target 6 ++ extra⟩,
   ⟨"./defer.js","import defer * as delayed from './target.js';" ++
      "globalThis.evaluations.push(5);delayed." ++ key ++ ";globalThis.evaluations.push(7);"⟩,
   ⟨"./unlock.js","import {blocker} from './init.js';globalThis.evaluations.push(3);blocker.resolve();"⟩,
   ⟨"./init.js","globalThis.evaluations=[];export const blocker=Promise.withResolvers();" ++
      "export const aStarted=Promise.withResolvers();"⟩]

theorem normal : Pass (scripts) := sound (by kernel_rfl)
theorem early : check (scripts "1,2,5,7,3,8,4,6") = false := by kernel_rfl
theorem sameLength : check (scripts "1,2,3,4,5,7,6,8") = false := by kernel_rfl
theorem thenKey : check (scripts (key := "then")) = false := by kernel_rfl
theorem different : check (scripts (cycle := "./target.js")) = false := by kernel_rfl
theorem bypass : check (scripts (target := "./first.js")) = false := by kernel_rfl
theorem duplicate : check (scripts (order := "[x,x]")) = false := by kernel_rfl
theorem suffix : check (scripts (extra := "throw 0;")) = false := by kernel_rfl

end JsProof.Test262.ModuleComponent.Control

#print axioms JsProof.Test262.ModuleComponent.Read.decoded
#print axioms JsProof.Test262.ModuleComponent.backEdge
#print axioms JsProof.Test262.ModuleComponent.member_pending
#print axioms JsProof.Test262.ModuleComponent.member_waits
#print axioms JsProof.Test262.ModuleComponent.root_wait
#print axioms JsProof.Test262.ModuleComponent.read_once
#print axioms JsProof.Test262.ModuleComponent.read_again
#print axioms JsProof.Test262.ModuleComponent.popped
#print axioms JsProof.Test262.ModuleComponent.cycle_of_graph
#print axioms JsProof.Test262.ModuleComponent.not_early
#print axioms JsProof.Test262.ModuleComponent.Queue.sameTurns
#print axioms JsProof.Test262.ModuleComponent.Queue.no_early_resume
#print axioms JsProof.Test262.ModuleComponent.Queue.no_early_inspection
#print axioms JsProof.Test262.ModuleComponent.activated
#print axioms JsProof.Test262.ModuleComponent.waiting
#print axioms JsProof.Test262.ModuleComponent.executed
#print axioms JsProof.Test262.ModuleComponent.no_middle_before_resume
#print axioms JsProof.Test262.ModuleComponent.wrong_root
#print axioms JsProof.Test262.ModuleComponent.replay
#print axioms JsProof.Test262.ModuleComponent.sound
#print axioms JsProof.Test262.ModuleComponent.Verified.determined
#print axioms JsProof.Test262.ModuleComponent.Control.normal
#print axioms JsProof.Test262.ModuleComponent.Control.early
#print axioms JsProof.Test262.ModuleComponent.Control.sameLength
#print axioms JsProof.Test262.ModuleComponent.Control.thenKey
#print axioms JsProof.Test262.ModuleComponent.Control.different
#print axioms JsProof.Test262.ModuleComponent.Control.bypass
#print axioms JsProof.Test262.ModuleComponent.Control.duplicate
#print axioms JsProof.Test262.ModuleComponent.Control.suffix
