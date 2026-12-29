import Test262ModuleDelivery

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 4400000
namespace JsProof.Test262.ModuleDelivery.Control
open Modules (File)

def install :=
  "var thenCallCount=0;var originalThen=Promise.prototype.then;" ++
  "Promise.prototype.then=function(onFulfilled,onRejected){thenCallCount++;" ++
  "return originalThen.call(this,onFulfilled,onRejected);};thenCallCount=0;var p="

def watch (expected : String) :=
  "originalThen.call(originalThen.call(p,mod=>{Promise.prototype.then=originalThen;" ++
  "assert.sameValue(thenCallCount," ++ expected ++ ");"

def scripts (count : Option String := none) (key := "amount") (early := "2,4")
    (target := "./wait.js") (awaited := true) (more := "") : List File :=
  let begin := "import './reset.js';"
  let load := "import.defer('./append.js')"
  let pre := match count with
    | none => load ++ ".then(mod=>{"
    | some x => install ++ load ++ ";" ++ watch x
  let post := if count.isSome then "}),$DONE,$DONE);" else "}).then($DONE,$DONE);"
  let effort := if awaited then "await Promise.resolve(0);" else ""
  [⟨"./root.js",begin ++ pre ++
     "assert.compareArray(globalThis.evaluations,[" ++ early ++ "]);mod." ++ key ++ ";" ++
     "assert.compareArray(globalThis.evaluations,[2,4,6]);" ++ post ++ more⟩,
   ⟨"./append.js","import '" ++ target ++ "';globalThis.evaluations.push(6);"⟩,
   ⟨"./reset.js","globalThis.evaluations=[];"⟩,
   ⟨"./wait.js","globalThis.evaluations.push(2);" ++ effort ++ "globalThis.evaluations.push(4);"⟩]

theorem base : Pass (scripts) := sound (by kernel_rfl)
theorem explicit : Pass (scripts (some "0")) := sound (by kernel_rfl)
theorem hook : check (scripts (some "1")) = false := by kernel_rfl
theorem activated : check (scripts (early := "2,4,6")) = false := by kernel_rfl
theorem thenKey : check (scripts (key := "then")) = false := by kernel_rfl
theorem changed : check (scripts (target := "./reset.js")) = false := by kernel_rfl
theorem missing : check (scripts (target := "./gone.js")) = false := by kernel_rfl
theorem noWait : check (scripts (awaited := false)) = false := by kernel_rfl
theorem suffix : check (scripts (more := "throw 1;")) = false := by kernel_rfl

def plain : List File :=
  [⟨"./shell.js","import './init.js';import.defer('./leaf.js').then(d=>{" ++
    "assert.compareArray(globalThis.evaluations,[]);d.ready;" ++
    "assert.compareArray(globalThis.evaluations,[88]);}).then($DONE,$DONE);"⟩,
   ⟨"./init.js","globalThis.evaluations=[];"⟩,
   ⟨"./leaf.js","globalThis.evaluations.push(88);"⟩]

theorem emptyJoin : Pass plain := sound (by kernel_rfl)

end JsProof.Test262.ModuleDelivery.Control

#print axioms JsProof.Test262.ModuleDelivery.Read.decoded
#print axioms JsProof.Test262.ModuleDelivery.Queue.direct
#print axioms JsProof.Test262.ModuleDelivery.Queue.counted
#print axioms JsProof.Test262.ModuleDelivery.Queue.unchanged
#print axioms JsProof.Test262.ModuleDelivery.Queue.quiet
#print axioms JsProof.Test262.ModuleDelivery.Queue.distinguishes
#print axioms JsProof.Test262.ModuleDelivery.prepared
#print axioms JsProof.Test262.ModuleDelivery.observed
#print axioms JsProof.Test262.ModuleDelivery.sound
#print axioms JsProof.Test262.ModuleDelivery.Verified.no_call
#print axioms JsProof.Test262.ModuleDelivery.Control.base
#print axioms JsProof.Test262.ModuleDelivery.Control.explicit
#print axioms JsProof.Test262.ModuleDelivery.Control.hook
#print axioms JsProof.Test262.ModuleDelivery.Control.activated
#print axioms JsProof.Test262.ModuleDelivery.Control.thenKey
#print axioms JsProof.Test262.ModuleDelivery.Control.changed
#print axioms JsProof.Test262.ModuleDelivery.Control.missing
#print axioms JsProof.Test262.ModuleDelivery.Control.noWait
#print axioms JsProof.Test262.ModuleDelivery.Control.suffix
#print axioms JsProof.Test262.ModuleDelivery.Control.emptyJoin
