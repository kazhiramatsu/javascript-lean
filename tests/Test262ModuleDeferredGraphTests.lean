import Test262ModuleDeferredOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleDeferredGraph.Control
open Modules (File)

private def fixture : File := ⟨"./log.js","globalThis.evaluations=[];"⟩
private def prefixCode := "import './log.js';import defer * as reader from './mid.js';"

def chained (expected : String) (done := "$DONE();") (awaited := "Promise.resolve(0)") : List File :=
  [⟨"./root.js",prefixCode ++ "import './peer.js';" ++
    "assert.compareArray(globalThis.evaluations,[" ++ expected ++ "]);" ++
    "reader.missing;reader.missing;" ++
    "assert.compareArray(globalThis.evaluations,['s','p','t','m']);" ++ done⟩,
   fixture,⟨"./mid.js","import './a.js';globalThis.evaluations.push('m');"⟩,
   ⟨"./a.js","globalThis.evaluations.push('s');await " ++ awaited ++ ";globalThis.evaluations.push('t');"⟩,
   ⟨"./peer.js","globalThis.evaluations.push('p');"⟩]

theorem suspended : check true true (chained "'s','p','t'") = true := by kernel_rfl
theorem eager : check true true (chained "'s','p','t','m'") = false := by kernel_rfl
theorem inline : check true true (chained "'s','t','p'") = false := by kernel_rfl
theorem missing_done : check true true (chained "'s','p','t'" "") = false := by kernel_rfl
theorem foreign : check true true (chained "'s','p','t'" "$DONE();" "foreign(0)") = false := by kernel_rfl

def stored (expression suffix : String) : List File :=
  [⟨"./root.js",prefixCode ++ "const held=reader.back;" ++
    "assert.compareArray(globalThis.evaluations,[2.1]);" ++ expression ++
    "assert.compareArray(globalThis.evaluations,[2.1" ++ suffix ++ "]);"⟩,
   fixture,⟨"./mid.js","import defer * as back from './more.js';" ++
    "globalThis.evaluations.push(2.1);export {back};"⟩,
   ⟨"./more.js","globalThis.evaluations.push(4);"⟩]

theorem second : check false true (stored "held.x;reader.back;held.y;" ",4") = true := by kernel_rfl
theorem excluded : check false true (stored "held.then;" "") = true := by kernel_rfl
theorem bound : check false true (stored "back.x;" ",4") = false := by kernel_rfl
theorem stale : check false true (stored "held.x;" "") = false := by kernel_rfl

def early (imports : String) : List File :=
  [⟨"./entry.js",imports⟩,⟨"./mod.js","export default 7;"⟩]

theorem empty : check false false (early "import defer * as m from './mod.js' with {};") = true := by kernel_rfl
theorem ordinary : check false false (early "import * as m from './mod.js';") = false := by kernel_rfl
theorem absent : check false false (early "import defer * as m from './lost.js';") = false := by kernel_rfl
theorem duplicate : check false false
    (early "import defer * as m from './mod.js';import defer * as m from './mod.js';") = false := by kernel_rfl

def shared (order : String) : List File :=
  [⟨"./root.js",prefixCode ++ "import defer * as other from './next.js';" ++
     "assert.compareArray(globalThis.evaluations,[" ++ order ++ "]);" ++
     "globalThis.evaluations=[];other.value;reader.value;" ++
     "assert.compareArray(globalThis.evaluations,['next','mid']);$DONE();"⟩,
   fixture,⟨"./mid.js","import './early.js';globalThis.evaluations.push('mid');"⟩,
   ⟨"./early.js","import './pre.js'\nglobalThis.evaluations.push('a');" ++
     "await Promise.resolve(0);globalThis.evaluations.push('b');"⟩,
   ⟨"./pre.js","globalThis.evaluations.push('p');"⟩,
   ⟨"./next.js","import './later.js';globalThis.evaluations.push('next');"⟩,
   ⟨"./later.js","import './early.js';globalThis.evaluations.push('c');" ++
     "await Promise.resolve(0);globalThis.evaluations.push('d');"⟩]

theorem resumes : check true true (shared "'p','a','b','c','d'") = true := by kernel_rfl
theorem pending : check true true (shared "'p','a','c','b','d'") = false := by kernel_rfl

def forwarded (expect : Nat) : List File :=
  [⟨"./root.js","import {reader} from './mid.js';" ++
     "assert.sameValue(reader[Symbol.toStringTag],'Deferred Module');" ++
     "assert.sameValue(globalThis.evaluations.length,1);" ++
     "assert.sameValue(reader.value," ++ toString expect ++ ");" ++
     "assert.compareArray(globalThis.evaluations,['mid','real']);"⟩,
   fixture,⟨"./mid.js","import './log.js';import defer * as reader from './more.js';" ++
     "globalThis.evaluations.push('mid');export {reader};"⟩,
   ⟨"./more.js","globalThis.evaluations.push('real');export let value=37;"⟩]

theorem forwarded_value : check false true (forwarded 37) = true := by kernel_rfl
theorem wrong_binding : check false true (forwarded 38) = false := by kernel_rfl
theorem bad_suffix : check false false
    (early "import defer * as m from './mod.js';m.value=3;") = false := by kernel_rfl

end JsProof.Test262.ModuleDeferredGraph.Control

#print axioms JsProof.Test262.ModuleDeferredGraph.equalLog_iff
#print axioms JsProof.Test262.ModuleDeferredGraph.Read.read_all
#print axioms JsProof.Test262.ModuleDeferredGraph.Read.decoded
#print axioms JsProof.Test262.ModuleDeferredGraph.gathered
#print axioms JsProof.Test262.ModuleDeferredGraph.first_async
#print axioms JsProof.Test262.ModuleDeferredGraph.shared_dependency
#print axioms JsProof.Test262.ModuleDeferredGraph.eager_request
#print axioms JsProof.Test262.ModuleDeferredGraph.start_queue
#print axioms JsProof.Test262.ModuleDeferredGraph.drained
#print axioms JsProof.Test262.ModuleDeferredGraph.Drains.completed
#print axioms JsProof.Test262.ModuleDeferredGraph.executed
#print axioms JsProof.Test262.ModuleDeferredGraph.shared_visit
#print axioms JsProof.Test262.ModuleDeferredGraph.initialized
#print axioms JsProof.Test262.ModuleDeferredGraph.Initial.idle
#print axioms JsProof.Test262.ModuleDeferredGraph.activated
#print axioms JsProof.Test262.ModuleDeferredGraph.then_unchanged
#print axioms JsProof.Test262.ModuleDeferredGraph.demand
#print axioms JsProof.Test262.ModuleDeferredGraph.follows
#print axioms JsProof.Test262.ModuleDeferredGraph.compared
#print axioms JsProof.Test262.ModuleDeferredGraph.sound
#print axioms JsProof.Test262.ModuleDeferredGraph.Verified.no_early_entry
#print axioms JsProof.Test262.ModuleDeferredGraph.reenter
#print axioms JsProof.Test262.ModuleDeferredGraph.requested
#print axioms JsProof.Test262.ModuleDeferredGraph.finished_ready
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.suspended
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.eager
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.inline
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.missing_done
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.foreign
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.second
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.excluded
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.bound
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.stale
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.empty
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.ordinary
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.absent
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.duplicate
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.resumes
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.pending
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.forwarded_value
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.wrong_binding
#print axioms JsProof.Test262.ModuleDeferredGraph.Control.bad_suffix
