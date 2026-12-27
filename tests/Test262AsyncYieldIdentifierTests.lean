import Test262AsyncYieldIdentifier
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncYieldIdentifier.Tests


def accepts (asyn : Bool) (body : String) : Bool :=
  match lexAll body with
  | .ok ts =>
    match parse ts with
    | some p => check asyn p
    | none => false
  | _ => false

def simpleSource (firstDone result gap : String) :=
  "var callCount=0;var gen={async *method(){callCount+=1;return" ++ gap ++
  "(function(arg){var yield=arg+1;return yield;}(yield))}}.method;" ++
  "var iter=gen();var item=iter.next();item.then(({done,value})=>{" ++
  "assert.sameValue(done," ++ firstDone ++ ");assert.sameValue(value,undefined);});" ++
  "item=iter.next(7);item.then(({done,value})=>{assert.sameValue(done,true);" ++
  "assert.sameValue(value," ++ result ++ ");}).then($DONE,$DONE);assert.sameValue(callCount,1);"

def spreadSource (symbol length : String) :=
  "var s=Symbol('s');var callCount=0;function*gen(){callCount+=1;" ++
  "yield {...yield yield,...(function(arg){var yield=arg;return {...yield};}(yield)),...yield,}}" ++
  "var iter=gen();var iter=gen();iter.next();iter.next();" ++
  "iter.next({x:3,a:9,b:7,[s]:8});iter.next({y:4,a:6,b:5,[s]:11});var item=iter.next({z:1,b:2});" ++
  "var value=item.value;assert.sameValue(item.done,false);assert.sameValue(value.x,3);" ++
  "assert.sameValue(value.y,4);assert.sameValue(value.z,1);assert.sameValue(value.a,6);" ++
  "assert.sameValue(value.b,2);assert.sameValue(value[s]," ++ symbol ++ ");" ++
  "assert(Object.prototype.hasOwnProperty.call(value,s),'s is an own property');" ++
  "assert.sameValue(Object.keys(value).length," ++ length ++ ");assert.sameValue(callCount,1);"

theorem arithmetic : accepts true (simpleSource "false" "8" "") = true := by kernel_rfl
theorem spreadObject : accepts false (spreadSource "11" "5") = true := by kernel_rfl
theorem firstRejected : accepts true (simpleSource "true" "8" "") = false := by kernel_rfl
theorem returnNewline : accepts true (simpleSource "false" "8" "/*\n*/") = false := by kernel_rfl

theorem badFinish : accepts true (simpleSource "false" "9" "") = false := by kernel_rfl

theorem symbolLastWins : accepts false (spreadSource "8" "5") = false := by kernel_rfl

theorem keysExcludeSymbol : accepts false (spreadSource "11" "6") = false := by kernel_rfl

theorem wrongMonitor : accepts false (simpleSource "false" "8" "") = false := by kernel_rfl

theorem extraStatement :
    accepts true (simpleSource "false" "8" "" ++ "$DONE();") = false := by kernel_rfl

theorem strictScript :
    accepts true ("'use strict';" ++ simpleSource "false" "8" "") = false := by kernel_rfl

theorem strictBinding : bindingAllowed true .nested = false := rfl
theorem yieldOperand : bindingAllowed false .operand = false := rfl

def mismatch : Program :=
  ⟨.method,true,.simple 7,some (.undefined true),.number true 8,1⟩

theorem unhandledDespiteDone :
    ((driver mismatch).run 5).map (fun t => (t.data.done,t.tasks.unhandled)) =
      some ([undef],[2]) := by kernel_rfl

def changed : Program := {mismatch with first := some (.undefined false),last := .number true 9}

theorem rejectedReporter :
    ((driver changed).run 5).map (fun t => (t.data.done,t.tasks.unhandled)) =
      some ([Async.Value.testError 1],[]) := by kernel_rfl

theorem notEnoughFuel :
    ((driver mismatch).run 4).isSome = false := by kernel_rfl


end JsProof.Test262.AsyncYieldIdentifier.Tests

#print axioms JsProof.Test262.AsyncYieldIdentifier.sym
#print axioms JsProof.Test262.AsyncYieldIdentifier.Sources
#print axioms JsProof.Test262.AsyncYieldIdentifier.Sources.first
#print axioms JsProof.Test262.AsyncYieldIdentifier.Sources.second
#print axioms JsProof.Test262.AsyncYieldIdentifier.Sources.last
#print axioms JsProof.Test262.AsyncYieldIdentifier.Sources.store
#print axioms JsProof.Test262.AsyncYieldIdentifier.Sources.interim
#print axioms JsProof.Test262.AsyncYieldIdentifier.Sources.result
#print axioms JsProof.Test262.AsyncYieldIdentifier.ops
#print axioms JsProof.Test262.AsyncYieldIdentifier.spread
#print axioms JsProof.Test262.AsyncYieldIdentifier.Spreads
#print axioms JsProof.Test262.AsyncYieldIdentifier.spreads_iff
#print axioms JsProof.Test262.AsyncYieldIdentifier.localCopy
#print axioms JsProof.Test262.AsyncYieldIdentifier.enumerableStrings
#print axioms JsProof.Test262.AsyncYieldIdentifier.exact_copies
#print axioms JsProof.Test262.AsyncYieldIdentifier.overrides
#print axioms JsProof.Test262.AsyncYieldIdentifier.undef
#print axioms JsProof.Test262.AsyncYieldIdentifier.numeral
#print axioms JsProof.Test262.AsyncYieldIdentifier.Body
#print axioms JsProof.Test262.AsyncYieldIdentifier.Phase
#print axioms JsProof.Test262.AsyncYieldIdentifier.Cursor
#print axioms JsProof.Test262.AsyncYieldIdentifier.Request
#print axioms JsProof.Test262.AsyncYieldIdentifier.Reply
#print axioms JsProof.Test262.AsyncYieldIdentifier.bare
#print axioms JsProof.Test262.AsyncYieldIdentifier.Body.initial
#print axioms JsProof.Test262.AsyncYieldIdentifier.Body.inputs
#print axioms JsProof.Test262.AsyncYieldIdentifier.Body.final
#print axioms JsProof.Test262.AsyncYieldIdentifier.Body.outputs
#print axioms JsProof.Test262.AsyncYieldIdentifier.pull
#print axioms JsProof.Test262.AsyncYieldIdentifier.drive
#print axioms JsProof.Test262.AsyncYieldIdentifier.drive_cons
#print axioms JsProof.Test262.AsyncYieldIdentifier.returned
#print axioms JsProof.Test262.AsyncYieldIdentifier.spread_history
#print axioms JsProof.Test262.AsyncYieldIdentifier.complete
#print axioms JsProof.Test262.AsyncYieldIdentifier.Layout
#print axioms JsProof.Test262.AsyncYieldIdentifier.Position
#print axioms JsProof.Test262.AsyncYieldIdentifier.bindingAllowed
#print axioms JsProof.Test262.AsyncYieldIdentifier.binding_iff
#print axioms JsProof.Test262.AsyncYieldIdentifier.Fields
#print axioms JsProof.Test262.AsyncYieldIdentifier.Fields.check
#print axioms JsProof.Test262.AsyncYieldIdentifier.Check
#print axioms JsProof.Test262.AsyncYieldIdentifier.Check.agrees
#print axioms JsProof.Test262.AsyncYieldIdentifier.Program
#print axioms JsProof.Test262.AsyncYieldIdentifier.Program.valid
#print axioms JsProof.Test262.AsyncYieldIdentifier.atIndex
#print axioms JsProof.Test262.AsyncYieldIdentifier.inspect
#print axioms JsProof.Test262.AsyncYieldIdentifier.compareSync
#print axioms JsProof.Test262.AsyncYieldIdentifier.sync
#print axioms JsProof.Test262.AsyncYieldIdentifier.Observed
#print axioms JsProof.Test262.AsyncYieldIdentifier.sync_iff
#print axioms JsProof.Test262.AsyncYieldIdentifier.observation
#print axioms JsProof.Test262.AsyncYieldIdentifier.Task
#print axioms JsProof.Test262.AsyncYieldIdentifier.Event
#print axioms JsProof.Test262.AsyncYieldIdentifier.Job
#print axioms JsProof.Test262.AsyncYieldIdentifier.Ops
#print axioms JsProof.Test262.AsyncYieldIdentifier.mark
#print axioms JsProof.Test262.AsyncYieldIdentifier.State
#print axioms JsProof.Test262.AsyncYieldIdentifier.Batch
#print axioms JsProof.Test262.AsyncYieldIdentifier.Driver
#print axioms JsProof.Test262.AsyncYieldIdentifier.World
#print axioms JsProof.Test262.AsyncYieldIdentifier.packet
#print axioms JsProof.Test262.AsyncYieldIdentifier.registration
#print axioms JsProof.Test262.AsyncYieldIdentifier.beginRequest
#print axioms JsProof.Test262.AsyncYieldIdentifier.initial
#print axioms JsProof.Test262.AsyncYieldIdentifier.launch
#print axioms JsProof.Test262.AsyncYieldIdentifier.resume
#print axioms JsProof.Test262.AsyncYieldIdentifier.observe
#print axioms JsProof.Test262.AsyncYieldIdentifier.report
#print axioms JsProof.Test262.AsyncYieldIdentifier.dispatch
#print axioms JsProof.Test262.AsyncYieldIdentifier.handle
#print axioms JsProof.Test262.AsyncYieldIdentifier.order
#print axioms JsProof.Test262.AsyncYieldIdentifier.clients
#print axioms JsProof.Test262.AsyncYieldIdentifier.accepted
#print axioms JsProof.Test262.AsyncYieldIdentifier.driver
#print axioms JsProof.Test262.AsyncYieldIdentifier.budget
#print axioms JsProof.Test262.AsyncYieldIdentifier.Executed
#print axioms JsProof.Test262.AsyncYieldIdentifier.Compatible
#print axioms JsProof.Test262.AsyncYieldIdentifier.begin_preserves
#print axioms JsProof.Test262.AsyncYieldIdentifier.start_preserves
#print axioms JsProof.Test262.AsyncYieldIdentifier.dispatch_preserves
#print axioms JsProof.Test262.AsyncYieldIdentifier.step_preserves
#print axioms JsProof.Test262.AsyncYieldIdentifier.execution
#print axioms JsProof.Test262.AsyncYieldIdentifier.job_count
#print axioms JsProof.Test262.AsyncYieldIdentifier.exact_fuel
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tokens
#print axioms JsProof.Test262.AsyncYieldIdentifier.lexAll
#print axioms JsProof.Test262.AsyncYieldIdentifier.limit
#print axioms JsProof.Test262.AsyncYieldIdentifier.asyncPrefix
#print axioms JsProof.Test262.AsyncYieldIdentifier.parameters
#print axioms JsProof.Test262.AsyncYieldIdentifier.header
#print axioms JsProof.Test262.AsyncYieldIdentifier.endDefinition
#print axioms JsProof.Test262.AsyncYieldIdentifier.inner
#print axioms JsProof.Test262.AsyncYieldIdentifier.definition
#print axioms JsProof.Test262.AsyncYieldIdentifier.iterator
#print axioms JsProof.Test262.AsyncYieldIdentifier.nextToken
#print axioms JsProof.Test262.AsyncYieldIdentifier.endNext
#print axioms JsProof.Test262.AsyncYieldIdentifier.beginItem
#print axioms JsProof.Test262.AsyncYieldIdentifier.spreadArgs
#print axioms JsProof.Test262.AsyncYieldIdentifier.test
#print axioms JsProof.Test262.AsyncYieldIdentifier.numberTest
#print axioms JsProof.Test262.AsyncYieldIdentifier.enterCallback
#print axioms JsProof.Test262.AsyncYieldIdentifier.leaveCallback
#print axioms JsProof.Test262.AsyncYieldIdentifier.response
#print axioms JsProof.Test262.AsyncYieldIdentifier.count
#print axioms JsProof.Test262.AsyncYieldIdentifier.simple
#print axioms JsProof.Test262.AsyncYieldIdentifier.owns
#print axioms JsProof.Test262.AsyncYieldIdentifier.keys
#print axioms JsProof.Test262.AsyncYieldIdentifier.fieldTest
#print axioms JsProof.Test262.AsyncYieldIdentifier.objects
#print axioms JsProof.Test262.AsyncYieldIdentifier.parseMode
#print axioms JsProof.Test262.AsyncYieldIdentifier.parse
#print axioms JsProof.Test262.AsyncYieldIdentifier.Accept
#print axioms JsProof.Test262.AsyncYieldIdentifier.check
#print axioms JsProof.Test262.AsyncYieldIdentifier.check_iff
#print axioms JsProof.Test262.AsyncYieldIdentifier.launch_count
#print axioms JsProof.Test262.AsyncYieldIdentifier.Pass
#print axioms JsProof.Test262.AsyncYieldIdentifier.pass
#print axioms JsProof.Test262.AsyncYieldIdentifier.Pass.replay
#print axioms JsProof.Test262.AsyncYieldIdentifier.Pass.immediate
#print axioms JsProof.Test262.AsyncYieldIdentifier.Pass.fifo
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.arithmetic
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.spreadObject
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.firstRejected
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.returnNewline
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.badFinish
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.symbolLastWins
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.keysExcludeSymbol
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.wrongMonitor
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.extraStatement
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.strictScript
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.strictBinding
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.yieldOperand
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.unhandledDespiteDone
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.rejectedReporter
#print axioms JsProof.Test262.AsyncYieldIdentifier.Tests.notEnoughFuel
