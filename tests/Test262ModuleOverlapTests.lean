import Test262Reflexivity
import Test262ModuleOverlap

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 29000
set_option maxHeartbeats 6200000
namespace JsProof.Test262.ModuleOverlap.Control
open Modules (File)

def setup := "export const logs=[];" ++
  "export const pB=Promise.withResolvers();export const pB_start=Promise.withResolvers();" ++
  "export const pE_start=Promise.withResolvers();"

def caller (expected : String) :=
  "import {logs,pB,pB_start,pE_start} from './signals.js';" ++
  "const pA=import('./before.js');let pD;" ++
  "pB_start.promise.then(()=>{return import('./pause.js');})" ++
  ".then(()=>{pD=import('./after.js');return pE_start.promise;})" ++
  ".then(()=>{pB.resolve();return Promise.all([pA,pD]);})" ++
  ".then(()=>{assert.compareArray(logs,[" ++ expected ++ "],'order');}).then($DONE,$DONE);"

def group (order lastEdge : String) : List File := [
  ⟨"./call.js",caller order⟩,
  ⟨"./pause.js","await 'break';"⟩,
  ⟨"./signals.js",setup⟩,
  ⟨"./before.js","import {logs} from './signals.js';import './gate.js';logs.push('one');"⟩,
  ⟨"./after.js","import {logs} from './signals.js';import './start.js';" ++
    "import '" ++ lastEdge ++ "';logs.push('two');"⟩,
  ⟨"./gate.js","import {pB,pB_start} from './signals.js';pB_start.resolve();await pB.promise;"⟩,
  ⟨"./start.js","import {pE_start} from './signals.js';pE_start.resolve();"⟩]

def labels := "'one','two'"

theorem accepted : Pass (group labels "./gate.js") := sound (by kernel_rfl)
theorem reset_order : check (group "'two','one'" "./gate.js") = false := by kernel_rfl
theorem unrelated : check (group labels "./pause.js") = false := by kernel_rfl
theorem no_signal : check (group labels "./gate.js" |>.take 6) = false := by kernel_rfl
theorem collision : check (group labels "./gate.js" ++ [⟨"./gate.js","await 1;"⟩]) = false :=
  by kernel_rfl
theorem new_owner : check (group labels "./missing.js") = false := by kernel_rfl
theorem repeated : check (group "'one','one'" "./gate.js") = false := by kernel_rfl

end JsProof.Test262.ModuleOverlap.Control

#print axioms JsProof.Test262.ModuleOverlap.Read.bodies
#print axioms JsProof.Test262.ModuleOverlap.Read.decoded
#print axioms JsProof.Test262.ModuleOverlap.linked
#print axioms JsProof.Test262.ModuleOverlap.Linked.shared
#print axioms JsProof.Test262.ModuleOverlap.prior_order
#print axioms JsProof.Test262.ModuleOverlap.still_active
#print axioms JsProof.Test262.ModuleOverlap.independent_completion
#print axioms JsProof.Test262.ModuleOverlap.built
#print axioms JsProof.Test262.ModuleOverlap.Traversals.unique
#print axioms JsProof.Test262.ModuleOverlap.progressed
#print axioms JsProof.Test262.ModuleOverlap.Progress.rank
#print axioms JsProof.Test262.ModuleOverlap.by_rank
#print axioms JsProof.Test262.ModuleOverlap.Released.ordered
#print axioms JsProof.Test262.ModuleOverlap.Released.all_turns
#print axioms JsProof.Test262.ModuleOverlap.Linked.effects
#print axioms JsProof.Test262.ModuleOverlap.Queue.protocol
#print axioms JsProof.Test262.ModuleOverlap.Queue.gate_pending
#print axioms JsProof.Test262.ModuleOverlap.Queue.no_early_check
#print axioms JsProof.Test262.ModuleOverlap.sound
#print axioms JsProof.Test262.ModuleOverlap.Verified.all_logs
#print axioms JsProof.Test262.ModuleOverlap.Verified.completed
#print axioms JsProof.Test262.ModuleOverlap.Control.accepted
#print axioms JsProof.Test262.ModuleOverlap.Control.reset_order
#print axioms JsProof.Test262.ModuleOverlap.Control.unrelated
#print axioms JsProof.Test262.ModuleOverlap.Control.no_signal
#print axioms JsProof.Test262.ModuleOverlap.Control.collision
#print axioms JsProof.Test262.ModuleOverlap.Control.new_owner
#print axioms JsProof.Test262.ModuleOverlap.Control.repeated
