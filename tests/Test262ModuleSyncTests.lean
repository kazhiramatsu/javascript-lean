import Test262ModuleSync
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleSync.Control
open Modules (File)

def selfCase (k : String) : List File :=
  [⟨"./entry.js","import defer * as me from './entry.js';assert.throws(TypeError,()=>me." ++ k ++ ");"⟩]

theorem current : check false (selfCase "missing") = true := by kernel_rfl
theorem then_key : check false (selfCase "then") = false := by kernel_rfl

private def checkFault := "assert(globalThis['fault slot'] instanceof TypeError);"
private def probe := "try{self.k;}catch(error){globalThis['fault slot']=error;}"
private def prefixCode := "import defer * as self from './child.js';"

def nested (prefixCode' suffix wait : String) : List File :=
  [⟨"./entry.js",prefixCode ++ prefixCode' ++ checkFault ++ suffix⟩,
   ⟨"./child.js",prefixCode ++ wait ++ probe⟩]

theorem demand : check false (nested "self.x;" "" "") = true := by kernel_rfl
theorem awaiting : check true (nested "" "self.k;$DONE();" "await Promise.resolve(0);") = true := by kernel_rfl
theorem dormant : check false (nested "" "" "") = false := by kernel_rfl
theorem late : check true (nested "self.x;" "self.k;$DONE();" "await Promise.resolve(0);") = false := by kernel_rfl
theorem wrong_metadata : check false (nested "" "self.k;$DONE();" "await Promise.resolve(0);") = false := by kernel_rfl

def other (x : String) : List File :=
  [⟨"./entry.js","import './child.js';" ++ checkFault⟩,
   ⟨"./child.js","import defer * as self from '" ++ x ++ "';" ++ probe⟩]

theorem parent : check false (other "./entry.js") = true := by kernel_rfl
theorem lost_parent : check false (other "./unknown.js") = false := by kernel_rfl

def flagCase (back namespaceKey : String) : List File :=
  [⟨"./entry.js","import './child.js';" ++ checkFault ++
     "assert(!globalThis['saved bit']);assert(!globalThis.dep3evaluated);"⟩,
   ⟨"./child.js","import defer * as self from './layer.js';globalThis.dep3evaluated=false;" ++
     probe ++ "globalThis['" ++ namespaceKey ++ "']=globalThis.dep3evaluated;"⟩,
   ⟨"./layer.js","import './flag.js';import '" ++ back ++ "';"⟩,
   ⟨"./flag.js","globalThis.dep3evaluated=true;"⟩]

theorem stops : check false (flagCase "./entry.js" "saved bit") = true := by kernel_rfl
theorem safe : check false (flagCase "./layer.js" "saved bit") = false := by kernel_rfl
theorem wrong_store : check false (flagCase "./entry.js" "other bit") = false := by kernel_rfl

end JsProof.Test262.ModuleSync.Control

#print axioms JsProof.Test262.ModuleSync.searched
#print axioms JsProof.Test262.ModuleSync.Checks.unique
#print axioms JsProof.Test262.ModuleSync.untouched
#print axioms JsProof.Test262.ModuleSync.refused
#print axioms JsProof.Test262.ModuleSync.running
#print axioms JsProof.Test262.ModuleSync.pending_component
#print axioms JsProof.Test262.ModuleSync.settled
#print axioms JsProof.Test262.ModuleSync.enough
#print axioms JsProof.Test262.ModuleSync.reuse
#print axioms JsProof.Test262.ModuleSync.Read.others
#print axioms JsProof.Test262.ModuleSync.Read.decoded
#print axioms JsProof.Test262.ModuleSync.placed
#print axioms JsProof.Test262.ModuleSync.sound
#print axioms JsProof.Test262.ModuleSync.Verified.flag
#print axioms JsProof.Test262.ModuleSync.Verified.skip_body
#print axioms JsProof.Test262.ModuleSync.Control.current
#print axioms JsProof.Test262.ModuleSync.Control.then_key
#print axioms JsProof.Test262.ModuleSync.Control.demand
#print axioms JsProof.Test262.ModuleSync.Control.awaiting
#print axioms JsProof.Test262.ModuleSync.Control.dormant
#print axioms JsProof.Test262.ModuleSync.Control.late
#print axioms JsProof.Test262.ModuleSync.Control.wrong_metadata
#print axioms JsProof.Test262.ModuleSync.Control.parent
#print axioms JsProof.Test262.ModuleSync.Control.lost_parent
#print axioms JsProof.Test262.ModuleSync.Control.stops
#print axioms JsProof.Test262.ModuleSync.Control.safe
#print axioms JsProof.Test262.ModuleSync.Control.wrong_store
