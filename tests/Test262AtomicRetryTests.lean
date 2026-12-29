import Test262AtomicRetry
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicRetry.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

open GeneratorMeta (ascii)

def ready :=
  "const RUNNING=0; $262.agent.start(`$262.agent.receiveBroadcast(function(sab){" ++
  "const i32a=new Int32Array(sab);Atomics.add(i32a,${RUNNING},1);$262.agent.leaving();});`);" ++
  "const i32a=new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*2));" ++
  "$262.agent.safeBroadcast(i32a);$262.agent.waitUntil(i32a,RUNNING,1);" ++
  "assert.sameValue(Atomics.notify(i32a,1,1),0,'blank');"

def round (v call : String) (count := "1") (status := "ok") :=
  "var woken=0;while((woken=Atomics.notify(" ++ v ++ call ++ "))===0);" ++
  "assert.sameValue(woken," ++ count ++ ",'wake');" ++
  "assert.sameValue($262.agent.getReport(),'" ++ status ++ "','status');"

def looped (first := ",undefined,1") (second := "") (mark := "RUNNING")
    (word := "WAIT_INDEX") (amount := "1") (status := "ok") :=
  "var WAIT_INDEX=0;var RUNNING=1;var NUMAGENT=2;" ++
  "for(var i=0;i<NUMAGENT;i++){$262.agent.start(`$262.agent.receiveBroadcast(" ++
  "function(sab){const i32a=new Int32Array(sab);Atomics.add(i32a,${" ++ mark ++ "},1);" ++
  "var status=Atomics.wait(i32a,${" ++ word ++ "},0);" ++
  "$262.agent.report(status);$262.agent.leaving();});`);}" ++
  "const i32a=new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*4));" ++
  "$262.agent.safeBroadcast(i32a);$262.agent.waitUntil(i32a,RUNNING,NUMAGENT);" ++
  "$262.agent.tryYield();" ++ round "i32a" first amount status ++ round "i32a" second

def various (big : Bool) (two := "2") (gap := "3") (timeout := "Infinity")
    (body := "") (later := ",0") :=
  let a := if big then "i64a" else "i32a"
  let view := if big then "BigInt64Array" else "Int32Array"
  let n := if big then "n" else ""
  let array := "const " ++ a ++ "=new " ++ view ++ "(new SharedArrayBuffer(" ++
    view ++ ".BYTES_PER_ELEMENT*5));"
  let start := fun i => "$262.agent.start(`$262.agent.receiveBroadcast(function(sab){const " ++
    a ++ "=new " ++ view ++ "(sab);Atomics.add(" ++ a ++ ",${RUNNING},1" ++ n ++ ");" ++
    "$262.agent.report(Atomics.wait(" ++ a ++ "," ++ i ++ ",0" ++ n ++ "," ++ timeout ++ "));" ++
    "$262.agent.leaving();});" ++ body ++ "`);"
  let blank := fun i => "assert.sameValue(Atomics.notify(" ++ a ++ "," ++ i ++ "),0,'blank');"
  "var NUMAGENT=2;var RUNNING=4;" ++ (if big then array else "") ++
    start "0" ++ start two ++ (if big then "" else array) ++
    "$262.agent.safeBroadcast(" ++ a ++ ");$262.agent.waitUntil(" ++ a ++ ",RUNNING," ++
    (if big then "BigInt(NUMAGENT)" else "NUMAGENT") ++ ");" ++ blank "1" ++ blank gap ++
    round a ",2" ++ round a later

#guard test ready
#guard test ready true
#guard !(test (ready ++ "after();"))
#guard !(test (ready.replace "},1)" "},0)"))
#guard !(test (ready.replace "1,1),0" "1,1),1"))
#guard !(test (ready.replace "1,1),0" "0,1),0"))
#guard test (looped)
#guard test (looped) true
#guard !(test (looped ",0,1"))
#guard !(test (looped (second := ",undefined")))
#guard !(test (looped (amount := "2")))
#guard !(test (looped (status := "timed-out")))
#guard !(test (looped (mark := "UNKNOWN")))
#guard !(test (looped (word := "RUNNING")))
#guard !(test ((looped).replace "i++" "i\n++"))
#guard !(test ((looped).replace "NUMAGENT=2" "NUMAGENT=3"))
#guard !(test ((looped).replace "===0" "===1"))
#guard !(test ((looped).replace "status);" "0);"))
#guard test (various true)
#guard test (various false) true
#guard !(test (various true (later := ",2")))
#guard !(test (various false (two := "0")))
#guard !(test (various true (gap := "2")))
#guard !(test (various false (timeout := "400")))
#guard !(test (various false (body := "extra();")))
#guard !(test ((various true).replace "0n," "0,"))
#guard !(test ((various true).replace "BigInt(NUMAGENT)" "NUMAGENT"))
#guard !(test ((various false).replace "getReport()" "getReportAsync()"))
#guard !(test ((various false).replace "var woken=0;" ""))

example : run true ⟨.idle,prescribed .idle⟩ = some 1 := by kernel_rfl
example : run false ⟨.pair .shared,loops .shared⟩ = some 4 := by kernel_rfl
example : run true ⟨.pair (.split .words),prescribed (.pair (.split .words))⟩ = some 6 :=
  by kernel_rfl
example : poll [0,0,0,1,0,1] = some (1,[0,1]) := by kernel_rfl
example : poll [0,0,0] = none := by kernel_rfl
example : evaluate (loops .shared) [0,0,1,1] [ascii "ok",ascii "ok"] = true := by kernel_rfl
example : evaluate (loops .shared) [0,1,1,0] [ascii "ok",ascii "ok"] = false := by kernel_rfl
example : evaluate (loops .shared) [2,0,1] [ascii "ok",ascii "ok"] = false := by kernel_rfl
example : evaluate (loops .shared) [1,1] [ascii "ok"] = false := by kernel_rfl
example : evaluate (loops .shared) [1,1] [ascii "timed-out",ascii "ok"] = false := by kernel_rfl
example : Pool.grant .shared (.pair .a) = some (.a,.sent .a true) := by kernel_rfl
example : Pool.grant (.split .cells) (.pair .a) = some (.b,.sent .b true) := by kernel_rfl
example : Pool.grant (.split .words) (.single .a) = none := by kernel_rfl
example : Pool.insert .a (.sent .a false) = none := by kernel_rfl
example : (Mode.args .shared 1).check Mode.shared.layout = some (0,.unlimited) := by kernel_rfl
example : (Mode.args (.split .words) 0).check (Mode.split .words).layout =
      some (16,.unlimited) := by kernel_rfl
example : (Mode.args (.split .cells) 0).check (Mode.split .cells).layout =
      some (8,.unlimited) := by kernel_rfl
example : ¬ Fair .shared (fun _ => .empty) := can_stall _
example (i j : Nat) : Steps .shared .empty (stagger .a i j) (.done .a) :=
  staggered (.inl rfl) _ _

example : resume ⟨1,ascii "ok"⟩ (.wake 2) = none := by kernel_rfl
example : resume ⟨1,ascii "ok"⟩ (.resolve 1 (ascii "ok")) = none := by kernel_rfl
example : block 1 (.positive (.ofNat 1)) AtomicAgent.View.cells.layout 0 0 = none := by kernel_rfl
example : block 1 .infinity AtomicAgent.View.cells.layout 1 0 = none := by kernel_rfl


end JsProof.Test262.AtomicRetry.Tests

#print axioms JsProof.Test262.AtomicRetry.Mode
#print axioms JsProof.Test262.AtomicRetry.Mode.view
#print axioms JsProof.Test262.AtomicRetry.Mode.key
#print axioms JsProof.Test262.AtomicRetry.Pool
#print axioms JsProof.Test262.AtomicRetry.Pool.live
#print axioms JsProof.Test262.AtomicRetry.Pool.queue
#print axioms JsProof.Test262.AtomicRetry.Pool.sentList
#print axioms JsProof.Test262.AtomicRetry.Pool.insert
#print axioms JsProof.Test262.AtomicRetry.Mode.request
#print axioms JsProof.Test262.AtomicRetry.Pool.grant
#print axioms JsProof.Test262.AtomicRetry.Pool.Valid
#print axioms JsProof.Test262.AtomicRetry.Command
#print axioms JsProof.Test262.AtomicRetry.Move
#print axioms JsProof.Test262.AtomicRetry.Steps
#print axioms JsProof.Test262.AtomicRetry.Move.valid
#print axioms JsProof.Test262.AtomicRetry.Steps.valid
#print axioms JsProof.Test262.AtomicRetry.held
#print axioms JsProof.Test262.AtomicRetry.slot
#print axioms JsProof.Test262.AtomicRetry.log
#print axioms JsProof.Test262.AtomicRetry.target
#print axioms JsProof.Test262.AtomicRetry.batch
#print axioms JsProof.Test262.AtomicRetry.same
#print axioms JsProof.Test262.AtomicRetry.same_iff
#print axioms JsProof.Test262.AtomicRetry.after
#print axioms JsProof.Test262.AtomicRetry.requested
#print axioms JsProof.Test262.AtomicRetry.inserted
#print axioms JsProof.Test262.AtomicRetry.missed
#print axioms JsProof.Test262.AtomicRetry.granted
#print axioms JsProof.Test262.AtomicRetry.Frame
#print axioms JsProof.Test262.AtomicRetry.initial
#print axioms JsProof.Test262.AtomicRetry.register
#print axioms JsProof.Test262.AtomicRetry.Frame.placed
#print axioms JsProof.Test262.AtomicRetry.Frame.gap
#print axioms JsProof.Test262.AtomicRetry.ring
#print axioms JsProof.Test262.AtomicRetry.Frame.miss
#print axioms JsProof.Test262.AtomicRetry.Frame.wake
#print axioms JsProof.Test262.AtomicRetry.Mode.call
#print axioms JsProof.Test262.AtomicRetry.fire
#print axioms JsProof.Test262.AtomicRetry.call_live
#print axioms JsProof.Test262.AtomicRetry.Actual
#print axioms JsProof.Test262.AtomicRetry.Actual.unique
#print axioms JsProof.Test262.AtomicRetry.grant_live
#print axioms JsProof.Test262.AtomicRetry.park_keeps
#print axioms JsProof.Test262.AtomicRetry.Steps.actual
#print axioms JsProof.Test262.AtomicRetry.Pool.left
#print axioms JsProof.Test262.AtomicRetry.weight
#print axioms JsProof.Test262.AtomicRetry.progress
#print axioms JsProof.Test262.AtomicRetry.Move.decreases
#print axioms JsProof.Test262.AtomicRetry.Steps.accounted
#print axioms JsProof.Test262.AtomicRetry.Steps.finished
#print axioms JsProof.Test262.AtomicRetry.Move.live
#print axioms JsProof.Test262.AtomicRetry.enabled
#print axioms JsProof.Test262.AtomicRetry.extend
#print axioms JsProof.Test262.AtomicRetry.Fair
#print axioms JsProof.Test262.AtomicRetry.Fair.finishes
#print axioms JsProof.Test262.AtomicRetry.inc
#print axioms JsProof.Test262.AtomicRetry.increment
#print axioms JsProof.Test262.AtomicRetry.Ready
#print axioms JsProof.Test262.AtomicRetry.Ready.ordered
#print axioms JsProof.Test262.AtomicRetry.Ready.serial
#print axioms JsProof.Test262.AtomicRetry.repeatLoad
#print axioms JsProof.Test262.AtomicRetry.Ready.repeat
#print axioms JsProof.Test262.AtomicRetry.two
#print axioms JsProof.Test262.AtomicRetry.two_ready
#print axioms JsProof.Test262.AtomicRetry.Weave
#print axioms JsProof.Test262.AtomicRetry.Cells
#print axioms JsProof.Test262.AtomicRetry.Clear
#print axioms JsProof.Test262.AtomicRetry.Joint
#print axioms JsProof.Test262.AtomicRetry.Joint.unique
#print axioms JsProof.Test262.AtomicRetry.Weave.commit
#print axioms JsProof.Test262.AtomicRetry.Weave.physical
#print axioms JsProof.Test262.AtomicRetry.loadFirst
#print axioms JsProof.Test262.AtomicRetry.load_first
#print axioms JsProof.Test262.AtomicRetry.Mode.layout
#print axioms JsProof.Test262.AtomicRetry.Mode.running
#print axioms JsProof.Test262.AtomicRetry.Mode.index
#print axioms JsProof.Test262.AtomicRetry.Mode.span
#print axioms JsProof.Test262.AtomicRetry.location
#print axioms JsProof.Test262.AtomicRetry.Mode.delay
#print axioms JsProof.Test262.AtomicRetry.delay
#print axioms JsProof.Test262.AtomicRetry.paired
#print axioms JsProof.Test262.AtomicRetry.unbounded
#print axioms JsProof.Test262.AtomicRetry.Arg
#print axioms JsProof.Test262.AtomicRetry.Arg.input
#print axioms JsProof.Test262.AtomicRetry.Arg.count
#print axioms JsProof.Test262.AtomicRetry.Notice
#print axioms JsProof.Test262.AtomicRetry.Notice.check
#print axioms JsProof.Test262.AtomicRetry.Mode.args
#print axioms JsProof.Test262.AtomicRetry.requested_byte
#print axioms JsProof.Test262.AtomicRetry.probes
#print axioms JsProof.Test262.AtomicRetry.counts
#print axioms JsProof.Test262.AtomicRetry.order
#print axioms JsProof.Test262.AtomicRetry.arrivals
#print axioms JsProof.Test262.AtomicRetry.Steps.forwarded
#print axioms JsProof.Test262.AtomicRetry.Feed
#print axioms JsProof.Test262.AtomicRetry.Steps.nonempty
#print axioms JsProof.Test262.AtomicRetry.Steps.feed
#print axioms JsProof.Test262.AtomicRetry.delivered
#print axioms JsProof.Test262.AtomicRetry.Receive
#print axioms JsProof.Test262.AtomicRetry.replies
#print axioms JsProof.Test262.AtomicRetry.receive_iff
#print axioms JsProof.Test262.AtomicRetry.report
#print axioms JsProof.Test262.AtomicRetry.Receive.once
#print axioms JsProof.Test262.AtomicRetry.Client
#print axioms JsProof.Test262.AtomicRetry.Claim
#print axioms JsProof.Test262.AtomicRetry.Program
#print axioms JsProof.Test262.AtomicRetry.loops
#print axioms JsProof.Test262.AtomicRetry.prescribed
#print axioms JsProof.Test262.AtomicRetry.poll
#print axioms JsProof.Test262.AtomicRetry.Assigned
#print axioms JsProof.Test262.AtomicRetry.assigned_iff
#print axioms JsProof.Test262.AtomicRetry.Feed.polled
#print axioms JsProof.Test262.AtomicRetry.evaluate
#print axioms JsProof.Test262.AtomicRetry.success
#print axioms JsProof.Test262.AtomicRetry.observed
#print axioms JsProof.Test262.AtomicRetry.verify
#print axioms JsProof.Test262.AtomicRetry.SourceState
#print axioms JsProof.Test262.AtomicRetry.fresh
#print axioms JsProof.Test262.AtomicRetry.totalChecks
#print axioms JsProof.Test262.AtomicRetry.baseline
#print axioms JsProof.Test262.AtomicRetry.run
#print axioms JsProof.Test262.AtomicRetry.Idle
#print axioms JsProof.Test262.AtomicRetry.serial_framed
#print axioms JsProof.Test262.AtomicRetry.idle
#print axioms JsProof.Test262.AtomicRetry.Drained
#print axioms JsProof.Test262.AtomicRetry.drained
#print axioms JsProof.Test262.AtomicRetry.Client.view
#print axioms JsProof.Test262.AtomicRetry.Client.width
#print axioms JsProof.Test262.AtomicRetry.Client.running
#print axioms JsProof.Test262.AtomicRetry.Client.agents
#print axioms JsProof.Test262.AtomicRetry.Capability
#print axioms JsProof.Test262.AtomicRetry.Pair
#print axioms JsProof.Test262.AtomicRetry.Behavior
#print axioms JsProof.Test262.AtomicRetry.Runs
#print axioms JsProof.Test262.AtomicRetry.run_iff
#print axioms JsProof.Test262.AtomicRetry.gaps
#print axioms JsProof.Test262.AtomicRetry.starved
#print axioms JsProof.Test262.AtomicRetry.can_stall
#print axioms JsProof.Test262.AtomicRetry.lex
#print axioms JsProof.Test262.AtomicRetry.binding
#print axioms JsProof.Test262.AtomicRetry.rendered
#print axioms JsProof.Test262.AtomicRetry.zero_index
#print axioms JsProof.Test262.AtomicRetry.expand
#print axioms JsProof.Test262.AtomicRetry.Expanded
#print axioms JsProof.Test262.AtomicRetry.expanded
#print axioms JsProof.Test262.AtomicRetry.pause
#print axioms JsProof.Test262.AtomicRetry.worker
#print axioms JsProof.Test262.AtomicRetry.verifyChild
#print axioms JsProof.Test262.AtomicRetry.Verified
#print axioms JsProof.Test262.AtomicRetry.verified
#print axioms JsProof.Test262.AtomicRetry.buffer
#print axioms JsProof.Test262.AtomicRetry.setup
#print axioms JsProof.Test262.AtomicRetry.start
#print axioms JsProof.Test262.AtomicRetry.Started
#print axioms JsProof.Test262.AtomicRetry.started
#print axioms JsProof.Test262.AtomicRetry.workers
#print axioms JsProof.Test262.AtomicRetry.Children
#print axioms JsProof.Test262.AtomicRetry.Children.size
#print axioms JsProof.Test262.AtomicRetry.generated
#print axioms JsProof.Test262.AtomicRetry.broadcast
#print axioms JsProof.Test262.AtomicRetry.Arg.tokens
#print axioms JsProof.Test262.AtomicRetry.call
#print axioms JsProof.Test262.AtomicRetry.expected
#print axioms JsProof.Test262.AtomicRetry.gap
#print axioms JsProof.Test262.AtomicRetry.retry
#print axioms JsProof.Test262.AtomicRetry.gapsAt
#print axioms JsProof.Test262.AtomicRetry.checks
#print axioms JsProof.Test262.AtomicRetry.identify
#print axioms JsProof.Test262.AtomicRetry.parse
#print axioms JsProof.Test262.AtomicRetry.Spawned
#print axioms JsProof.Test262.AtomicRetry.consumed
#print axioms JsProof.Test262.AtomicRetry.many
#print axioms JsProof.Test262.AtomicRetry.stagger
#print axioms JsProof.Test262.AtomicRetry.staggered
#print axioms JsProof.Test262.AtomicRetry.together
#print axioms JsProof.Test262.AtomicRetry.infinite_misses
#print axioms JsProof.Test262.AtomicRetry.Runs.completeTrace
#print axioms JsProof.Test262.AtomicRetry.Runs.existsTrace
#print axioms JsProof.Test262.AtomicRetry.Pool.known
#print axioms JsProof.Test262.AtomicRetry.Move.arrived
#print axioms JsProof.Test262.AtomicRetry.Steps.arrived
#print axioms JsProof.Test262.AtomicRetry.fifo
#print axioms JsProof.Test262.AtomicRetry.Suspended
#print axioms JsProof.Test262.AtomicRetry.block
#print axioms JsProof.Test262.AtomicRetry.resume
#print axioms JsProof.Test262.AtomicRetry.returns
#print axioms JsProof.Test262.AtomicRetry.wake_only
#print axioms JsProof.Test262.AtomicRetry.succeeds
#print axioms JsProof.Test262.AtomicRetry.check
#print axioms JsProof.Test262.AtomicRetry.Effects
#print axioms JsProof.Test262.AtomicRetry.succeeds_iff
#print axioms JsProof.Test262.AtomicRetry.check_iff
#print axioms JsProof.Test262.AtomicRetry.Pass
#print axioms JsProof.Test262.AtomicRetry.pass_both
#print axioms JsProof.Test262.AtomicRetry.pass_sloppy
#print axioms JsProof.Test262.AtomicRetry.pass_strict
#print axioms JsProof.Test262.AtomicRetry.replay
#print axioms JsProof.Test262.AtomicRetry.Pass.effects
#print axioms JsProof.Test262.AtomicRetry.Pass.retry_budget
#print axioms JsProof.Test262.AtomicRetry.Pass.fifo
