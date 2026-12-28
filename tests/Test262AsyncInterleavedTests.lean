import Test262AsyncInterleaved
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.Interleaved.Tests

def verified (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false

def walkCase (middle : String) :=
  "const actual=[];const expected=['Promise: 2'," ++ middle ++ ",'Promise: 0'];" ++
  "const iterations=1;async function* naturalNumbers(start){let current=start;" ++
  "while(current>0){yield Promise.resolve(current--);}}" ++
  "async function trigger(){for await(const num of naturalNumbers(iterations)){" ++
  "actual.push('Await: '+num);}}async function checkAssertions(){" ++
  "assert.compareArray(actual,expected,'Async/await and promises should be interleaved');}" ++
  "function countdown(counter){actual.push('Promise: '+counter);if(counter>0){" ++
  "return Promise.resolve(counter-1).then(countdown);}else{" ++
  "checkAssertions().then($DONE,$DONE);}}trigger();countdown(iterations*2);"

example : verified (walkCase "'Promise: 1','Await: 1'") = true := by kernel_rfl
example : verified (walkCase "'Await: 1','Promise: 1'") = false := by kernel_rfl

example : verified (walkCase "'Promise: 1','Await: 1'" ++ "actual.push(42);") = false :=
  by kernel_rfl
example : check ⟨.walk 0,[promised 0]⟩ = true := by kernel_rfl
example : check ⟨.walk 2,[promised 4,promised 3,awaited 2,promised 2,
    promised 1,awaited 1,promised 0]⟩ = true := by kernel_rfl
example : check ⟨.walk 4,promised 8 :: traces (schedule 4)⟩ = true := by kernel_rfl
example : check ⟨.pair,[awaited 1,promised 1,awaited 2,promised 2]⟩ = true := by kernel_rfl
example : check ⟨.pair,[awaited 1,awaited 2,promised 1,promised 2]⟩ = false := by kernel_rfl
example : check ⟨.generator,[text "await",.number 1,text "await",.number 2]⟩ = true :=
  by kernel_rfl
example : check ⟨.generator,[text "await",.number 1,.number 2,text "await"]⟩ = false :=
  by kernel_rfl

example : ordered .generator [(.first,success),(.second,success),(.afterSecond,success),
    (.compare,success),(.report 5,success)] = false := by kernel_rfl
example : receipt active 5 (front 1) = none := by kernel_rfl
example : (visible [(.install 8 5,success),(.consume 1 3,object 3),(.forward 5 9,success)]) =
    [.consume 1] := by kernel_rfl


end JsProof.Test262.Interleaved.Tests

#print axioms JsProof.Test262.Interleaved.Pulse
#print axioms JsProof.Test262.Interleaved.Entry
#print axioms JsProof.Test262.Interleaved.text
#print axioms JsProof.Test262.Interleaved.decimal
#print axioms JsProof.Test262.Interleaved.promised
#print axioms JsProof.Test262.Interleaved.awaited
#print axioms JsProof.Test262.Interleaved.emitted
#print axioms JsProof.Test262.Interleaved.producer
#print axioms JsProof.Test262.Interleaved.timer
#print axioms JsProof.Test262.Interleaved.generated
#print axioms JsProof.Test262.Interleaved.active
#print axioms JsProof.Test262.Interleaved.front
#print axioms JsProof.Test262.Interleaved.schedule
#print axioms JsProof.Test262.Interleaved.cycle
#print axioms JsProof.Test262.Interleaved.length
#print axioms JsProof.Test262.Interleaved.Flavor
#print axioms JsProof.Test262.Interleaved.Program
#print axioms JsProof.Test262.Interleaved.Reaction
#print axioms JsProof.Test262.Interleaved.Status
#print axioms JsProof.Test262.Interleaved.State
#print axioms JsProof.Test262.Interleaved.Tasks
#print axioms JsProof.Test262.Interleaved.Job
#print axioms JsProof.Test262.Interleaved.Op
#print axioms JsProof.Test262.Interleaved.World
#print axioms JsProof.Test262.Interleaved.success
#print axioms JsProof.Test262.Interleaved.mismatch
#print axioms JsProof.Test262.Interleaved.number
#print axioms JsProof.Test262.Interleaved.object
#print axioms JsProof.Test262.Interleaved.exposed
#print axioms JsProof.Test262.Interleaved.visible
#print axioms JsProof.Test262.Interleaved.request
#print axioms JsProof.Test262.Interleaved.timerOps
#print axioms JsProof.Test262.Interleaved.notifyOps
#print axioms JsProof.Test262.Interleaved.first
#print axioms JsProof.Test262.Interleaved.launch
#print axioms JsProof.Test262.Interleaved.appended
#print axioms JsProof.Test262.Interleaved.observed
#print axioms JsProof.Test262.Interleaved.Commands
#print axioms JsProof.Test262.Interleaved.simple
#print axioms JsProof.Test262.Interleaved.consume
#print axioms JsProof.Test262.Interleaved.tick
#print axioms JsProof.Test262.Interleaved.report
#print axioms JsProof.Test262.Interleaved.instructions
#print axioms JsProof.Test262.Interleaved.appendAdoption
#print axioms JsProof.Test262.Interleaved.fire
#print axioms JsProof.Test262.Interleaved.concrete
#print axioms JsProof.Test262.Interleaved.traces
#print axioms JsProof.Test262.Interleaved.added
#print axioms JsProof.Test262.Interleaved.writes
#print axioms JsProof.Test262.Interleaved.valid
#print axioms JsProof.Test262.Interleaved.monitor
#print axioms JsProof.Test262.Interleaved.handle
#print axioms JsProof.Test262.Interleaved.instrumented
#print axioms JsProof.Test262.Interleaved.handled
#print axioms JsProof.Test262.Interleaved.erase
#print axioms JsProof.Test262.Interleaved.install_local
#print axioms JsProof.Test262.Interleaved.fire_local
#print axioms JsProof.Test262.Interleaved.retained
#print axioms JsProof.Test262.Interleaved.transition
#print axioms JsProof.Test262.Interleaved.simulation
#print axioms JsProof.Test262.Interleaved.order
#print axioms JsProof.Test262.Interleaved.observations
#print axioms JsProof.Test262.Interleaved.receipt
#print axioms JsProof.Test262.Interleaved.receipt_sound
#print axioms JsProof.Test262.Interleaved.receipt_replay
#print axioms JsProof.Test262.Interleaved.receipt_iff
#print axioms JsProof.Test262.Interleaved.budget
#print axioms JsProof.Test262.Interleaved.applicable
#print axioms JsProof.Test262.Interleaved.initialOK
#print axioms JsProof.Test262.Interleaved.tags
#print axioms JsProof.Test262.Interleaved.ordered
#print axioms JsProof.Test262.Interleaved.settled
#print axioms JsProof.Test262.Interleaved.allSettled
#print axioms JsProof.Test262.Interleaved.settled_iff
#print axioms JsProof.Test262.Interleaved.finalOK
#print axioms JsProof.Test262.Interleaved.evaluate
#print axioms JsProof.Test262.Interleaved.accept
#print axioms JsProof.Test262.Interleaved.check
#print axioms JsProof.Test262.Interleaved.Execution
#print axioms JsProof.Test262.Interleaved.details
#print axioms JsProof.Test262.Interleaved.check_iff
#print axioms JsProof.Test262.Interleaved.Execution.observations
#print axioms JsProof.Test262.Interleaved.Execution.walk
#print axioms JsProof.Test262.Interleaved.Execution.budget_exact
#print axioms JsProof.Test262.Interleaved.Execution.frame
#print axioms JsProof.Test262.Interleaved.piece
#print axioms JsProof.Test262.Interleaved.scan
#print axioms JsProof.Test262.Interleaved.lex
#print axioms JsProof.Test262.Interleaved.field
#print axioms JsProof.Test262.Interleaved.fields
#print axioms JsProof.Test262.Interleaved.declarations
#print axioms JsProof.Test262.Interleaved.compare
#print axioms JsProof.Test262.Interleaved.append
#print axioms JsProof.Test262.Interleaved.done
#print axioms JsProof.Test262.Interleaved.pushAwait
#print axioms JsProof.Test262.Interleaved.callAsync
#print axioms JsProof.Test262.Interleaved.showNumber
#print axioms JsProof.Test262.Interleaved.chain
#print axioms JsProof.Test262.Interleaved.pair
#print axioms JsProof.Test262.Interleaved.generator
#print axioms JsProof.Test262.Interleaved.producing
#print axioms JsProof.Test262.Interleaved.consuming
#print axioms JsProof.Test262.Interleaved.walk
#print axioms JsProof.Test262.Interleaved.parse
#print axioms JsProof.Test262.Interleaved.Pass
#print axioms JsProof.Test262.Interleaved.pass_both
#print axioms JsProof.Test262.Interleaved.checked
#print axioms JsProof.Test262.Interleaved.replay
