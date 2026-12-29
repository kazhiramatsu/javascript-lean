import Test262Reflexivity
import Test262ModuleSchedule

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 5400000
namespace JsProof.Test262.ModuleSchedule.Control
open Modules (File)

def ring (order : String) : List File := [
  ⟨"./run.mjs","import './init.js';import './root.js';import './watch.js';" ++
    "assert.compareArray(globalThis.logs,[" ++ order ++ "]);$DONE();"⟩,
  ⟨"./init.js","globalThis.logs=[];"⟩,
  ⟨"./watch.js","import './step.js';globalThis.logs.push('w');"⟩,
  ⟨"./step.js","import './root.js';globalThis.logs.push('a');await 0;globalThis.logs.push('b');"⟩,
  ⟨"./root.js","import './step.js';globalThis.logs.push('c');await 0;globalThis.logs.push('d');"⟩]

def diamond (order : String) : List File := [
  ⟨"./run.js","import './a.js';import './b.js';import './c.js';" ++
    "assert.sameValue(globalThis.test262,'" ++ order ++ "');"⟩,
  ⟨"./c.js","import './a.js';globalThis.test262+='c';"⟩,
  ⟨"./b.js","import './base.js';globalThis.test262+='b';"⟩,
  ⟨"./base.js","await null;globalThis.test262='0';"⟩,
  ⟨"./a.js","import './base.js';globalThis.test262+='a';"⟩]

theorem cycle : Pass true (ring "'a','b','c','d','w'") := sound (by kernel_rfl)
theorem early : check true (ring "'a','b','c','w','d'") = false := by kernel_rfl
theorem dependency_once : Pass false (diamond "0abc") := sound (by kernel_rfl)
theorem notice_order : check false (diamond "0acb") = false := by kernel_rfl
theorem wrong_harness : check true (diamond "0abc") = false := by kernel_rfl
theorem unlinked : check false
    [⟨"./run.js","import './absent.js';assert.sameValue(globalThis.test262,'x');"⟩] =
    false := by kernel_rfl
theorem uninitialized : check true [
    ⟨"./a.js","import './b.js';assert.compareArray(globalThis.logs,['x']);$DONE();"⟩,
    ⟨"./b.js","globalThis.logs.push('x');"⟩] = false := by kernel_rfl
theorem unsupported : check false [
    ⟨"./a.js","import './b.js';assert.sameValue(globalThis.test262,'s');"⟩,
    ⟨"./b.js","globalThis.test262='s';await sideEffect();"⟩] = false := by kernel_rfl

end JsProof.Test262.ModuleSchedule.Control

#print axioms JsProof.Test262.ModuleSchedule.Read.bodies
#print axioms JsProof.Test262.ModuleSchedule.Read.decoded
#print axioms JsProof.Test262.ModuleSchedule.accepted
#print axioms JsProof.Test262.ModuleSchedule.observed
#print axioms JsProof.Test262.ModuleSchedule.Observes.entry_last
#print axioms JsProof.Test262.ModuleSchedule.sound
#print axioms JsProof.Test262.ModuleSchedule.Verified.all_runs
#print axioms JsProof.Test262.ModuleSchedule.Control.cycle
#print axioms JsProof.Test262.ModuleSchedule.Control.early
#print axioms JsProof.Test262.ModuleSchedule.Control.dependency_once
#print axioms JsProof.Test262.ModuleSchedule.Control.notice_order
#print axioms JsProof.Test262.ModuleSchedule.Control.wrong_harness
#print axioms JsProof.Test262.ModuleSchedule.Control.unlinked
#print axioms JsProof.Test262.ModuleSchedule.Control.uninitialized
#print axioms JsProof.Test262.ModuleSchedule.Control.unsupported
