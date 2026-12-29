import Test262ModuleCoordination

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleCoordination.Control
open Modules (File)

def channel (k r j : String) :=
  "export let " ++ r ++ "," ++ j ++ ";export const " ++ k ++
  "=new Promise((r,j)=>(" ++ r ++ "=r," ++ j ++ "=j));"

def promises : File :=
  ⟨"./signals.js",channel "done" "resolveDone" "rejectDone" ++
   channel "first" "resolveFirst" "rejectFirst" ++
   channel "second" "resolveSecond" "rejectSecond" ++
   channel "third" "resolveThird" "rejectThird"⟩

def watched (site : String) :=
  "try{ref.amount;}catch(error){globalThis['stage " ++ site ++ "']=error;}"

def scripts (via := false) (wanted := "17") (noBreak := " ") (second := "two")
    (parent := "./start.js") : List File :=
  let root : File := ⟨"./entry.js",
    "import {done} from './signals.js';import './start.js';asyncTest(async()=>{await done;" ++
    "assert(globalThis['stage one'] instanceof TypeError);" ++
    "assert(globalThis['stage two'] instanceof TypeError);" ++
    "assert.sameValue(globalThis['last amount']," ++ wanted ++ ");});"⟩
  let body := "export let amount=17;"
  let provider : File := ⟨"./start.js",
    "import {resolveFirst,resolveThird,second} from './signals.js';import './read.js'\n" ++
    "await Promise.resolve();resolveFirst();await second;resolveThird();" ++
    (if via then "" else body)⟩
  let extra : List File := if via then
    [⟨"./bridge.js","import defer * as side from '" ++ parent ++ "';" ++ body⟩] else []
  let observe : File := ⟨"./read.js",
    "import {first,third,resolveSecond,rejectDone,resolveDone} from './signals.js';" ++
    "import defer * as ref from '" ++ (if via then "./bridge.js" else parent) ++ "';" ++
    watched "one" ++ "first.then(()=>{" ++ watched second ++
    "resolveSecond();}).then(()=>{return" ++ noBreak ++
    "third.then(()=>{let n=ref.amount;globalThis['last amount']=n;})}).then(resolveDone,rejectDone);"⟩
  [root,provider] ++ extra ++ [observe,promises]

theorem direct : Pass (scripts) := sound (by kernel_rfl)
theorem deferred : Pass (scripts true) := sound (by kernel_rfl)
theorem wrong : check (scripts true "18") = false := by kernel_rfl
theorem line : check (scripts (noBreak := "\n")) = false := by kernel_rfl
theorem duplicate : check (scripts (second := "one")) = false := by kernel_rfl
theorem unknown : check (scripts (second := "other")) = false := by kernel_rfl
theorem changed : check (scripts true (parent := "./read.js")) = false := by kernel_rfl
theorem fifo : (do resume (← initial) .first) = none := by kernel_rfl

def inputs : ModuleSync.Inputs :=
  ⟨[("middle",.valid (Modules.record [.request {name := "leaf"} .effect]))],
    fun x => if x = "middle" then .linked false else .evaluated false⟩

theorem one : ModuleFrontier.walk inputs 5 [] ["middle","leaf","middle"] =
    some ["leaf"] := by kernel_rfl
theorem short : ModuleFrontier.walk inputs 4 [] ["middle","leaf","middle"] =
    none := by kernel_rfl

end JsProof.Test262.ModuleCoordination.Control

#print axioms JsProof.Test262.ModuleFrontier.walked
#print axioms JsProof.Test262.ModuleFrontier.Gathers.unique
#print axioms JsProof.Test262.ModuleFrontier.Gathers.checked
#print axioms JsProof.Test262.ModuleFrontier.Gathers.empty_iff
#print axioms JsProof.Test262.ModuleFrontier.contains
#print axioms JsProof.Test262.ModuleFrontier.Gathers.avoids
#print axioms JsProof.Test262.ModuleFrontier.Gathers.once

#print axioms JsProof.Test262.ModuleCoordination.order
#print axioms JsProof.Test262.ModuleCoordination.ran
#print axioms JsProof.Test262.ModuleCoordination.execution
#print axioms JsProof.Test262.ModuleCoordination.Read.decoded
#print axioms JsProof.Test262.ModuleCoordination.blocked
#print axioms JsProof.Test262.ModuleCoordination.published
#print axioms JsProof.Test262.ModuleCoordination.sound
#print axioms JsProof.Test262.ModuleCoordination.Control.direct
#print axioms JsProof.Test262.ModuleCoordination.Control.deferred
#print axioms JsProof.Test262.ModuleCoordination.Control.wrong
#print axioms JsProof.Test262.ModuleCoordination.Control.line
#print axioms JsProof.Test262.ModuleCoordination.Control.duplicate
#print axioms JsProof.Test262.ModuleCoordination.Control.unknown
#print axioms JsProof.Test262.ModuleCoordination.Control.changed
#print axioms JsProof.Test262.ModuleCoordination.Control.fifo
#print axioms JsProof.Test262.ModuleCoordination.Control.one
#print axioms JsProof.Test262.ModuleCoordination.Control.short
