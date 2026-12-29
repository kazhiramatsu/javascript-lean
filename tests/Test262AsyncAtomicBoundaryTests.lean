import Test262AsyncAtomicBoundary
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicBoundary.Tests

open GeneratorMeta (ascii)

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"



def head (n : String) (gs : String) :=
  "(async()=>{var sab=new SharedArrayBuffer(" ++ n ++ ");var good_indices=[" ++ gs ++ "];"
def init (ctor z : String) :=
  "var view=new " ++ ctor ++ "(sab,32,20);view[0]=" ++ z ++ ";"
def observation (label x : String) :=
  "$262.agent.report('" ++ label ++ " '+(await Atomics.waitAsync(view,0," ++ x ++ ",0).value))"
def remaining (z x : String) (idx := "Idx") (waitFor := "await ") :=
  "const results=[];for(let IdxGen of good_indices){let Idx=IdxGen(view);view.fill(" ++ z ++
  "); Atomics.store(view,Idx," ++ x ++ ");results.push(" ++ waitFor ++ "Atomics.waitAsync(view," ++ idx ++ "," ++ z ++
  ").value);}$262.agent.report('C '+results.join(','));$262.agent.leaving();})();"
def check (k x : String) :=
  "assert.sameValue(outcomes[" ++ k ++ "],'" ++ x ++ "','status');"
def main (content answer : String) (count := "3") (inc := "i++") (less := "<") (method := "getReportAsync") (helper := "asyncTest") :=
  lead ++ "$262.agent.start(`" ++ content ++ "`);" ++ helper ++ "(async()=>{const outcomes=[];" ++
  "for(let i=0;i" ++ less ++ count ++ ";" ++ inc ++ "){outcomes.push(await $262.agent." ++ method ++ "());}" ++
  check "0" "A timed-out" ++ check "1" "B not-equal" ++ check "2" answer ++ "});"
def narrow (gs : String) (gap := "\n") :=
  head "1024" gs ++ init "Int32Array" "0" ++ observation "A" "0" ++ gap ++
    observation "B" "37" ++ ";" ++ remaining "0" "37"
def large (size := "2048") (v := "37n") (idx := "Idx") (waitFor := "await ") :=
  head size "(view)=>({toString:()=>'0',valueOf:false}),(view)=>'-0'" ++
    init "BigInt64Array" "0n" ++ observation "A" "0n" ++ ";" ++
    observation "B" v ++ ";" ++ remaining "0n" v idx waitFor

def wide := large (size := "2048")

def one := "C not-equal"
def two := "C not-equal,not-equal"
def last := "(view)=>view.length-1"

example : test (main (narrow last) one) = true := by kernel_rfl
#guard test (main wide two) true == true
#guard test (main (narrow "(view)=>0/-1,(view)=>({valueOf:()=>0})") two) == true
#guard test (main (narrow last) two) == false
#guard test (main (narrow last " ") one) == false
#guard test (main (narrow last) one "4") == false
#guard test (main (narrow last) one ++ ";") == false
#guard test (main (narrow "(view)${x}=>'-0'") one) == false
#guard test (main (narrow "(view)=>view.length") one) == false
#guard test (main (narrow "(view)\n=>0/-1") one) == false
#guard test (main (narrow "(view)=>({toString:()=>'0',valueOf:true})") one) == false
#guard test (main (wide ++ "globalThis.extra=1;") two) == false
#guard test (main (large (v := "37")) two) == false
#guard test (main (large "1024") two) == false
#guard test (main (large (idx := "0")) two) == false
#guard test (main (large (waitFor := "")) two) == false
#guard test (main wide two (inc := "i\n++")) == false
#guard test (main wide two (less := "<=")) == false
#guard test (main wide two (method := "getReport")) == false
#guard test (main wide two (helper := "other")) == false

example : worker (ascii (large (v := "37"))) = none := by kernel_rfl
example : worker (ascii (narrow last " ")) = none := by kernel_rfl
example : worker (ascii (narrow "(view)\n=>0/-1")) = none := by kernel_rfl
example : run false ⟨false,[.last],[ascii "A timed-out",ascii "B not-equal",ascii two]⟩ =
    none := by kernel_rfl
example : (launch false [65]).map (fun t => t.queue.length) = some 1 := by kernel_rfl


end JsProof.Test262.AsyncAtomicBoundary.Tests

#print axioms JsProof.Test262.AsyncAtomicBoundary.element
#print axioms JsProof.Test262.AsyncAtomicBoundary.physical
#print axioms JsProof.Test262.AsyncAtomicBoundary.literal
#print axioms JsProof.Test262.AsyncAtomicBoundary.bounds
#print axioms JsProof.Test262.AsyncAtomicBoundary.reaches
#print axioms JsProof.Test262.AsyncAtomicBoundary.reached
#print axioms JsProof.Test262.AsyncAtomicBoundary.two_indices
#print axioms JsProof.Test262.AsyncAtomicBoundary.at_zero
#print axioms JsProof.Test262.AsyncAtomicBoundary.hooks
#print axioms JsProof.Test262.AsyncAtomicBoundary.valueOf_twice
#print axioms JsProof.Test262.AsyncAtomicBoundary.fallback_twice
#print axioms JsProof.Test262.AsyncAtomicBoundary.signed_zero
#print axioms JsProof.Test262.AsyncAtomicBoundary.expect
#print axioms JsProof.Test262.AsyncAtomicBoundary.wait
#print axioms JsProof.Test262.AsyncAtomicBoundary.wait_iff
#print axioms JsProof.Test262.AsyncAtomicBoundary.immediate
#print axioms JsProof.Test262.AsyncAtomicBoundary.start
#print axioms JsProof.Test262.AsyncAtomicBoundary.loop
#print axioms JsProof.Test262.AsyncAtomicBoundary.checked
#print axioms JsProof.Test262.AsyncAtomicBoundary.load_zero
#print axioms JsProof.Test262.AsyncAtomicBoundary.setup
#print axioms JsProof.Test262.AsyncAtomicBoundary.code
#print axioms JsProof.Test262.AsyncAtomicBoundary.history
#print axioms JsProof.Test262.AsyncAtomicBoundary.publish
#print axioms JsProof.Test262.AsyncAtomicBoundary.awaited
#print axioms JsProof.Test262.AsyncAtomicBoundary.results
#print axioms JsProof.Test262.AsyncAtomicBoundary.slots
#print axioms JsProof.Test262.AsyncAtomicBoundary.joined
#print axioms JsProof.Test262.AsyncAtomicBoundary.outputs
#print axioms JsProof.Test262.AsyncAtomicBoundary.reports
#print axioms JsProof.Test262.AsyncAtomicBoundary.truthy
#print axioms JsProof.Test262.AsyncAtomicBoundary.countdown
#print axioms JsProof.Test262.AsyncAtomicBoundary.Iteration
#print axioms JsProof.Test262.AsyncAtomicBoundary.iterations
#print axioms JsProof.Test262.AsyncAtomicBoundary.Produced
#print axioms JsProof.Test262.AsyncAtomicBoundary.produce
#print axioms JsProof.Test262.AsyncAtomicBoundary.launch
#print axioms JsProof.Test262.AsyncAtomicBoundary.Busy
#print axioms JsProof.Test262.AsyncAtomicBoundary.Started
#print axioms JsProof.Test262.AsyncAtomicBoundary.launched
#print axioms JsProof.Test262.AsyncAtomicBoundary.Collect
#print axioms JsProof.Test262.AsyncAtomicBoundary.collect
#print axioms JsProof.Test262.AsyncAtomicBoundary.Collect.unique
#print axioms JsProof.Test262.AsyncAtomicBoundary.Started.unique
#print axioms JsProof.Test262.AsyncAtomicBoundary.args
#print axioms JsProof.Test262.AsyncAtomicBoundary.Completion
#print axioms JsProof.Test262.AsyncAtomicBoundary.invoke
#print axioms JsProof.Test262.AsyncAtomicBoundary.Closed
#print axioms JsProof.Test262.AsyncAtomicBoundary.closed
#print axioms JsProof.Test262.AsyncAtomicBoundary.Closed.unique
#print axioms JsProof.Test262.AsyncAtomicBoundary.judged
#print axioms JsProof.Test262.AsyncAtomicBoundary.judged_supported
#print axioms JsProof.Test262.AsyncAtomicBoundary.Consumption
#print axioms JsProof.Test262.AsyncAtomicBoundary.consume
#print axioms JsProof.Test262.AsyncAtomicBoundary.Consumption.unique
#print axioms JsProof.Test262.AsyncAtomicBoundary.Consumption.success
#print axioms JsProof.Test262.AsyncAtomicBoundary.Consumption.rejected
#print axioms JsProof.Test262.AsyncAtomicBoundary.Program
#print axioms JsProof.Test262.AsyncAtomicBoundary.collectResults
#print axioms JsProof.Test262.AsyncAtomicBoundary.collected
#print axioms JsProof.Test262.AsyncAtomicBoundary.evaluate
#print axioms JsProof.Test262.AsyncAtomicBoundary.evaluated
#print axioms JsProof.Test262.AsyncAtomicBoundary.run
#print axioms JsProof.Test262.AsyncAtomicBoundary.Runs
#print axioms JsProof.Test262.AsyncAtomicBoundary.run_iff
#print axioms JsProof.Test262.AsyncAtomicBoundary.Counts
#print axioms JsProof.Test262.AsyncAtomicBoundary.three
#print axioms JsProof.Test262.AsyncAtomicBoundary.mailbox
#print axioms JsProof.Test262.AsyncAtomicBoundary.intact
#print axioms JsProof.Test262.AsyncAtomicBoundary.delivered
#print axioms JsProof.Test262.AsyncAtomicBoundary.live
#print axioms JsProof.Test262.AsyncAtomicBoundary.can_finish
#print axioms JsProof.Test262.AsyncAtomicBoundary.delivery
#print axioms JsProof.Test262.AsyncAtomicBoundary.Passed
#print axioms JsProof.Test262.AsyncAtomicBoundary.Runs.observed
#print axioms JsProof.Test262.AsyncAtomicBoundary.wrong
#print axioms JsProof.Test262.AsyncAtomicBoundary.scriptToken
#print axioms JsProof.Test262.AsyncAtomicBoundary.workerToken
#print axioms JsProof.Test262.AsyncAtomicBoundary.Scanner.ordinary
#print axioms JsProof.Test262.AsyncAtomicBoundary.Scanner.scan
#print axioms JsProof.Test262.AsyncAtomicBoundary.Scanner.Scanned
#print axioms JsProof.Test262.AsyncAtomicBoundary.Scanner.scan_sound
#print axioms JsProof.Test262.AsyncAtomicBoundary.lex
#print axioms JsProof.Test262.AsyncAtomicBoundary.scanned
#print axioms JsProof.Test262.AsyncAtomicBoundary.scanWorker
#print axioms JsProof.Test262.AsyncAtomicBoundary.worker_scanned
#print axioms JsProof.Test262.AsyncAtomicBoundary.asyncBody
#print axioms JsProof.Test262.AsyncAtomicBoundary.shape
#print axioms JsProof.Test262.AsyncAtomicBoundary.fallback
#print axioms JsProof.Test262.AsyncAtomicBoundary.generator
#print axioms JsProof.Test262.AsyncAtomicBoundary.indices
#print axioms JsProof.Test262.AsyncAtomicBoundary.arg
#print axioms JsProof.Test262.AsyncAtomicBoundary.header
#print axioms JsProof.Test262.AsyncAtomicBoundary.direct
#print axioms JsProof.Test262.AsyncAtomicBoundary.body
#print axioms JsProof.Test262.AsyncAtomicBoundary.worker
#print axioms JsProof.Test262.AsyncAtomicBoundary.worker_consumed
#print axioms JsProof.Test262.AsyncAtomicBoundary.preamble
#print axioms JsProof.Test262.AsyncAtomicBoundary.collectThree
#print axioms JsProof.Test262.AsyncAtomicBoundary.same
#print axioms JsProof.Test262.AsyncAtomicBoundary.checks
#print axioms JsProof.Test262.AsyncAtomicBoundary.readProgram
#print axioms JsProof.Test262.AsyncAtomicBoundary.parse
#print axioms JsProof.Test262.AsyncAtomicBoundary.consumed
#print axioms JsProof.Test262.AsyncAtomicBoundary.Spawned
#print axioms JsProof.Test262.AsyncAtomicBoundary.generated
#print axioms JsProof.Test262.AsyncAtomicBoundary.succeeds
#print axioms JsProof.Test262.AsyncAtomicBoundary.check
#print axioms JsProof.Test262.AsyncAtomicBoundary.Effects
#print axioms JsProof.Test262.AsyncAtomicBoundary.succeeds_iff
#print axioms JsProof.Test262.AsyncAtomicBoundary.check_iff
#print axioms JsProof.Test262.AsyncAtomicBoundary.Pass
#print axioms JsProof.Test262.AsyncAtomicBoundary.pass_both
#print axioms JsProof.Test262.AsyncAtomicBoundary.pass_sloppy
#print axioms JsProof.Test262.AsyncAtomicBoundary.pass_strict
#print axioms JsProof.Test262.AsyncAtomicBoundary.replay
#print axioms JsProof.Test262.AsyncAtomicBoundary.Pass.observes
#print axioms JsProof.Test262.AsyncAtomicBoundary.Pass.completes
