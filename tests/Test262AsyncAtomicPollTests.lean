import Test262AsyncAtomicPoll
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicPoll.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"





def view (big : Bool) (n : String) :=
  let ctor := if big then "BigInt64Array" else "Int32Array"
  lead ++ "const " ++ (if big then "i64a" else "i32a") ++ "=new " ++ ctor ++
    "(new SharedArrayBuffer(" ++ ctor ++ ".BYTES_PER_ELEMENT*" ++ n ++ "));"

def checkTime (iife : Bool) (op := ">") (delay := "1000") :=
  "let lifespan=" ++ delay ++ ";let start=$262.agent.monotonicNow();" ++
  (if iife then "(" else "") ++ "function wait(){let elapsed=$262.agent.monotonicNow()-start;" ++
  "if(elapsed" ++ op ++ "lifespan){$DONE('Test timed out');return;}"

def endCheck (again := "0") :=
  "$DONE();return;}$262.agent.setTimeout(wait," ++ again ++ ");}"

def direct (expected := "timed-out") (delay := "1") (op := ">") (other := "value")
    (act := "result") (size := "8") (again := "0") (lap := "1000") :=
  view false size ++ "let {async," ++ other ++ "}=Atomics.waitAsync(i32a,0,0," ++ delay ++
    ");let outcome=null;" ++ checkTime false op lap ++
    "if(outcome==='" ++ expected ++ "'){" ++ endCheck again ++
    "wait();value.then(result=>(outcome=" ++ act ++ "),$DONE);"

def claim (i expected : String) := "assert.sameValue(outcomes[" ++ i ++ "],'" ++ expected ++ "','');"

def allThree (big : Bool) (scalar := "true") (ordinary := "valueOf")
    (exotic := "toPrimitive") (gap := " ") (expected := "timed-out")
    (last := "2") (trail := "") (action := "(outcomes=results)") (pause := "") :=
  let use := if big then "i64a,0,0n," else "i32a,0,0,"
  let wait := fun arg : String => "Atomics.waitAsync(" ++ use ++ arg ++ ").value"
  view big "4" ++ "const valueOf={valueOf(){return" ++ gap ++ "true;}};" ++
    "const toPrimitive={[Symbol.toPrimitive](){return true;}};let outcomes=[];" ++
    checkTime true ++ "if(outcomes.length){" ++ claim "0" "timed-out" ++
    claim "1" "timed-out" ++ claim last expected ++ endCheck ++ ")();" ++
    "Promise.all([" ++ wait scalar ++ "," ++ wait ordinary ++ "," ++ wait exotic ++ trail ++
    "]).then(results" ++ pause ++ "=>" ++ action ++ ",$DONE);"

open AsyncAtomicExpiry (expired)
example : over t0 edge = some false := over_iff.mpr boundary
example : over t0 past = some true := over_iff.mpr exceeded
example : reaction ⟨.single,[expired]⟩ true (some [expired]) = .deadline := by kernel_rfl
example : reaction ⟨.single,[expired]⟩ false none = .later := by kernel_rfl
example : reaction ⟨.single,[expired]⟩ false (some [expired]) = .complete := by kernel_rfl
example : Decision.complete.calls = [[]] := rfl
example : Decision.deadline.calls = [[GeneratorMeta.ascii "Test timed out"]] := rfl
example : (timeout 0 0 2 (enrolled (.group true))).2.waiting 0 =
    [AsyncAtomicNotify.sleeper 0 4, AsyncAtomicNotify.sleeper 0 6] := by kernel_rfl
example : (timeout 0 0 6 (enrolled (.group false))).2.waiting 0 =
    [AsyncAtomicNotify.sleeper 0 2, AsyncAtomicNotify.sleeper 0 4] := by kernel_rfl
example : (timeout 0 0 4 (enrolled (.group false))).2.waiting 0 =
    [AsyncAtomicNotify.sleeper 0 2, AsyncAtomicNotify.sleeper 0 6] := by kernel_rfl
example : (timeout 0 0 1 (enrolled (.group false))).1 = false := by kernel_rfl
example : execute (.group false) [.expiry 2,.expiry 2,.expiry 4,.job,.job,.job] = none :=
  by kernel_rfl
example : execute (.group true) [.job,.expiry 2,.expiry 4,.expiry 6,.job,.job] = none :=
  by kernel_rfl
example : execute (.group false) (timeline (.group false) .cba .separate) =
    some (summary (.group false) .cba) := by kernel_rfl
example : (summary (.group false) .cba).order = [2,1,0] := rfl
example : (summary (.group true) .bca).reported = some [expired,expired,expired] := rfl
#guard test (direct "") == false
#guard test (direct "timed-out") == true
#guard test (direct "timed-out") true == true
#guard test (direct "ok") == false
#guard test (direct (delay := "0")) == false
#guard test (direct (delay := "true")) == false
#guard test (direct (op := ">=")) == false
#guard test (direct (other := "x")) == false
#guard test (direct (size := "4")) == false
#guard test (direct (again := "1")) == false
#guard test (direct (lap := "999")) == false
#guard test (direct (act := "'timed-out'")) == false
#guard test (allThree false (trail := ",")) == true
#guard test (allThree true (action := "outcomes=results")) true == true
#guard test (allThree true (last := "1")) == false
#guard test (allThree true (gap := "\n")) == false
#guard test (allThree true (scalar := "1")) == false
#guard test (allThree false (ordinary := "toPrimitive")) == false
#guard test (allThree true (exotic := "true")) == false
#guard test (allThree false (expected := "ok")) == false
#guard test (allThree true (trail := ",,")) == false
#guard test (allThree false (pause := "\n")) == false
#guard test (allThree true (action := "outcomes=outcomes")) == false
#guard test (allThree true ++ ";") == false


end JsProof.Test262.AsyncAtomicPoll.Tests

#print axioms JsProof.Test262.AsyncAtomicPoll.Kind
#print axioms JsProof.Test262.AsyncAtomicPoll.Kind.layout
#print axioms JsProof.Test262.AsyncAtomicPoll.Kind.first
#print axioms JsProof.Test262.AsyncAtomicPoll.Operand
#print axioms JsProof.Test262.AsyncAtomicPoll.Kind.inputs
#print axioms JsProof.Test262.AsyncAtomicPoll.Kind.zero
#print axioms JsProof.Test262.AsyncAtomicPoll.Operand.value
#print axioms JsProof.Test262.AsyncAtomicPoll.Operand.next
#print axioms JsProof.Test262.AsyncAtomicPoll.delay
#print axioms JsProof.Test262.AsyncAtomicPoll.initial
#print axioms JsProof.Test262.AsyncAtomicPoll.loads
#print axioms JsProof.Test262.AsyncAtomicPoll.physical
#print axioms JsProof.Test262.AsyncAtomicPoll.Issued
#print axioms JsProof.Test262.AsyncAtomicPoll.Issued.observe
#print axioms JsProof.Test262.AsyncAtomicPoll.issue
#print axioms JsProof.Test262.AsyncAtomicPoll.Operand.calls
#print axioms JsProof.Test262.AsyncAtomicPoll.Issued.append
#print axioms JsProof.Test262.AsyncAtomicPoll.Registered
#print axioms JsProof.Test262.AsyncAtomicPoll.register
#print axioms JsProof.Test262.AsyncAtomicPoll.Registered.calls
#print axioms JsProof.Test262.AsyncAtomicPoll.Registered.entries
#print axioms JsProof.Test262.AsyncAtomicPoll.Registered.effects
#print axioms JsProof.Test262.AsyncAtomicPoll.blank
#print axioms JsProof.Test262.AsyncAtomicPoll.enrolled
#print axioms JsProof.Test262.AsyncAtomicPoll.Registered.installed
#print axioms JsProof.Test262.AsyncAtomicPoll.detach
#print axioms JsProof.Test262.AsyncAtomicPoll.removed
#print axioms JsProof.Test262.AsyncAtomicPoll.absent_iff
#print axioms JsProof.Test262.AsyncAtomicPoll.timeout
#print axioms JsProof.Test262.AsyncAtomicPoll.inactive
#print axioms JsProof.Test262.AsyncAtomicPoll.timeout_event
#print axioms JsProof.Test262.AsyncAtomicPoll.singleton
#print axioms JsProof.Test262.AsyncAtomicPoll.value
#print axioms JsProof.Test262.AsyncAtomicPoll.State
#print axioms JsProof.Test262.AsyncAtomicPoll.prepare
#print axioms JsProof.Test262.AsyncAtomicPoll.Starts
#print axioms JsProof.Test262.AsyncAtomicPoll.starts
#print axioms JsProof.Test262.AsyncAtomicPoll.State.due
#print axioms JsProof.Test262.AsyncAtomicPoll.cell
#print axioms JsProof.Test262.AsyncAtomicPoll.cell_set
#print axioms JsProof.Test262.AsyncAtomicPoll.State.store
#print axioms JsProof.Test262.AsyncAtomicPoll.State.release
#print axioms JsProof.Test262.AsyncAtomicPoll.State.assign
#print axioms JsProof.Test262.AsyncAtomicPoll.State.react
#print axioms JsProof.Test262.AsyncAtomicPoll.Task
#print axioms JsProof.Test262.AsyncAtomicPoll.step
#print axioms JsProof.Test262.AsyncAtomicPoll.drive
#print axioms JsProof.Test262.AsyncAtomicPoll.State.stale
#print axioms JsProof.Test262.AsyncAtomicPoll.State.mature
#print axioms JsProof.Test262.AsyncAtomicPoll.State.alreadyCalled
#print axioms JsProof.Test262.AsyncAtomicPoll.State.beforeLast
#print axioms JsProof.Test262.AsyncAtomicPoll.State.last
#print axioms JsProof.Test262.AsyncAtomicPoll.Steps
#print axioms JsProof.Test262.AsyncAtomicPoll.drive_iff
#print axioms JsProof.Test262.AsyncAtomicPoll.Steps.unique
#print axioms JsProof.Test262.AsyncAtomicPoll.Steps.append
#print axioms JsProof.Test262.AsyncAtomicPoll.Steps.cut
#print axioms JsProof.Test262.AsyncAtomicPoll.Order
#print axioms JsProof.Test262.AsyncAtomicPoll.Order.triple
#print axioms JsProof.Test262.AsyncAtomicPoll.Order.slots
#print axioms JsProof.Test262.AsyncAtomicPoll.slot
#print axioms JsProof.Test262.AsyncAtomicPoll.tickets
#print axioms JsProof.Test262.AsyncAtomicPoll.Pace
#print axioms JsProof.Test262.AsyncAtomicPoll.timeline
#print axioms JsProof.Test262.AsyncAtomicPoll.Interleave
#print axioms JsProof.Test262.AsyncAtomicPoll.Admitted
#print axioms JsProof.Test262.AsyncAtomicPoll.admitted
#print axioms JsProof.Test262.AsyncAtomicPoll.cover
#print axioms JsProof.Test262.AsyncAtomicPoll.Before
#print axioms JsProof.Test262.AsyncAtomicPoll.prior
#print axioms JsProof.Test262.AsyncAtomicPoll.prior_iff
#print axioms JsProof.Test262.AsyncAtomicPoll.Before.steps
#print axioms JsProof.Test262.AsyncAtomicPoll.Before.waiting
#print axioms JsProof.Test262.AsyncAtomicPoll.Kind.answer
#print axioms JsProof.Test262.AsyncAtomicPoll.Kind.results
#print axioms JsProof.Test262.AsyncAtomicPoll.Summary
#print axioms JsProof.Test262.AsyncAtomicPoll.record
#print axioms JsProof.Test262.AsyncAtomicPoll.summary
#print axioms JsProof.Test262.AsyncAtomicPoll.execute
#print axioms JsProof.Test262.AsyncAtomicPoll.single
#print axioms JsProof.Test262.AsyncAtomicPoll.scheduled
#print axioms JsProof.Test262.AsyncAtomicPoll.Finished
#print axioms JsProof.Test262.AsyncAtomicPoll.finished_iff
#print axioms JsProof.Test262.AsyncAtomicPoll.finishes
#print axioms JsProof.Test262.AsyncAtomicPoll.Finished.trace
#print axioms JsProof.Test262.AsyncAtomicPoll.Finished.facts
#print axioms JsProof.Test262.AsyncAtomicPoll.Finished.stable
#print axioms JsProof.Test262.AsyncAtomicPoll.limit
#print axioms JsProof.Test262.AsyncAtomicPoll.over
#print axioms JsProof.Test262.AsyncAtomicPoll.Timed
#print axioms JsProof.Test262.AsyncAtomicPoll.over_iff
#print axioms JsProof.Test262.AsyncAtomicPoll.Timed.exact
#print axioms JsProof.Test262.AsyncAtomicPoll.t0
#print axioms JsProof.Test262.AsyncAtomicPoll.edge
#print axioms JsProof.Test262.AsyncAtomicPoll.past
#print axioms JsProof.Test262.AsyncAtomicPoll.beginning
#print axioms JsProof.Test262.AsyncAtomicPoll.boundary
#print axioms JsProof.Test262.AsyncAtomicPoll.exceeded
#print axioms JsProof.Test262.AsyncAtomicPoll.Program
#print axioms JsProof.Test262.AsyncAtomicPoll.Decision
#print axioms JsProof.Test262.AsyncAtomicPoll.reaction
#print axioms JsProof.Test262.AsyncAtomicPoll.poll
#print axioms JsProof.Test262.AsyncAtomicPoll.first
#print axioms JsProof.Test262.AsyncAtomicPoll.finalCheck
#print axioms JsProof.Test262.AsyncAtomicPoll.Decision.calls
#print axioms JsProof.Test262.AsyncAtomicPoll.Decision.tests
#print axioms JsProof.Test262.AsyncAtomicPoll.strictPrefix
#print axioms JsProof.Test262.AsyncAtomicPoll.answerAt
#print axioms JsProof.Test262.AsyncAtomicPoll.Snapshot
#print axioms JsProof.Test262.AsyncAtomicPoll.Snapshot.correct
#print axioms JsProof.Test262.AsyncAtomicPoll.Snapshot.characterize
#print axioms JsProof.Test262.AsyncAtomicPoll.Event
#print axioms JsProof.Test262.AsyncAtomicPoll.tasks
#print axioms JsProof.Test262.AsyncAtomicPoll.pollCount
#print axioms JsProof.Test262.AsyncAtomicPoll.Loop
#print axioms JsProof.Test262.AsyncAtomicPoll.Loop.steps
#print axioms JsProof.Test262.AsyncAtomicPoll.Loop.checked
#print axioms JsProof.Test262.AsyncAtomicPoll.Loop.jobs
#print axioms JsProof.Test262.AsyncAtomicPoll.Loop.retry
#print axioms JsProof.Test262.AsyncAtomicPoll.Stop
#print axioms JsProof.Test262.AsyncAtomicPoll.Stop.once
#print axioms JsProof.Test262.AsyncAtomicPoll.track
#print axioms JsProof.Test262.AsyncAtomicPoll.track_polls
#print axioms JsProof.Test262.AsyncAtomicPoll.Finished.progress
#print axioms JsProof.Test262.AsyncAtomicPoll.Stage
#print axioms JsProof.Test262.AsyncAtomicPoll.Kind.setup
#print axioms JsProof.Test262.AsyncAtomicPoll.Kind.probes
#print axioms JsProof.Test262.AsyncAtomicPoll.run
#print axioms JsProof.Test262.AsyncAtomicPoll.Runs
#print axioms JsProof.Test262.AsyncAtomicPoll.run_iff
#print axioms JsProof.Test262.AsyncAtomicPoll.Runs.boot
#print axioms JsProof.Test262.AsyncAtomicPoll.Runs.outcomes
#print axioms JsProof.Test262.AsyncAtomicPoll.Runs.unserved
#print axioms JsProof.Test262.AsyncAtomicPoll.Kind.binding
#print axioms JsProof.Test262.AsyncAtomicPoll.Kind.beforePoll
#print axioms JsProof.Test262.AsyncAtomicPoll.earliest
#print axioms JsProof.Test262.AsyncAtomicPoll.erased
#print axioms JsProof.Test262.AsyncAtomicPoll.Runs.starting
#print axioms JsProof.Test262.AsyncAtomicPoll.part
#print axioms JsProof.Test262.AsyncAtomicPoll.lex
#print axioms JsProof.Test262.AsyncAtomicPoll.scanned
#print axioms JsProof.Test262.AsyncAtomicPoll.timer
#print axioms JsProof.Test262.AsyncAtomicPoll.repeatAfter
#print axioms JsProof.Test262.AsyncAtomicPoll.one
#print axioms JsProof.Test262.AsyncAtomicPoll.comparison
#print axioms JsProof.Test262.AsyncAtomicPoll.item
#print axioms JsProof.Test262.AsyncAtomicPoll.three
#print axioms JsProof.Test262.AsyncAtomicPoll.readProgram
#print axioms JsProof.Test262.AsyncAtomicPoll.parse
#print axioms JsProof.Test262.AsyncAtomicPoll.consumed
#print axioms JsProof.Test262.AsyncAtomicPoll.succeeds
#print axioms JsProof.Test262.AsyncAtomicPoll.check
#print axioms JsProof.Test262.AsyncAtomicPoll.Effects
#print axioms JsProof.Test262.AsyncAtomicPoll.succeeds_iff
#print axioms JsProof.Test262.AsyncAtomicPoll.check_iff
#print axioms JsProof.Test262.AsyncAtomicPoll.Pass
#print axioms JsProof.Test262.AsyncAtomicPoll.pass_both
#print axioms JsProof.Test262.AsyncAtomicPoll.pass_sloppy
#print axioms JsProof.Test262.AsyncAtomicPoll.pass_strict
#print axioms JsProof.Test262.AsyncAtomicPoll.replay
#print axioms JsProof.Test262.AsyncAtomicPoll.Pass.classifies
#print axioms JsProof.Test262.AsyncAtomicPoll.Pass.delay
