import Test262SmTypedWalk
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedWalk.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
open Objects.Iteration
example : checkSample .key ⟨.direct 1,[.single (SmTypedSeries.cell 1)]⟩ = false := by kernel_rfl
example : checkSample .value ⟨.literal [7],[.single (SmTypedSeries.cell 8)]⟩ = false := by kernel_rfl
example : manual [] [.single .undef] = false := by kernel_rfl
example : checkInput (.direct 11) = false := by kernel_rfl
example : toStringOk .entry (.literal [7]) [48,44,55] = true := by kernel_rfl
example : toStringOk .value (.literal [7]) [48,44,55] = false := by kernel_rfl
example : toStringOk .key (.literal [7]) [48] = true := by kernel_rfl
example : piece false '.' ['.','.'] = some (.symbol (.word "..."),[]) := by kernel_rfl
example : piece false '/' ['.','/',','] = some (.symbol (.word "#dot-literal"),[',']) := by kernel_rfl
example : piece false '.' [' ','.','.'] = some (.symbol .dot,[' ','.','.']) := by kernel_rfl
example : rejectedCalls .key [] = none := by kernel_rfl
example : next [⟨.word "assert",false⟩] = none := by kernel_rfl

def source := "var otherGlobal=$262.createRealm().global;for(var constructor of anyTypedArrayConstructors){assert.sameValue(constructor.prototype.entries.length,0);assert.sameValue(constructor.prototype.entries.name,\"entries\");assert.deepEqual([...new constructor(0).entries()],[]);assert.deepEqual([...new constructor(1).entries()],[[0,0]]);assert.deepEqual([...new constructor(2).entries()],[[0,0],[1,0]]);assert.deepEqual([...new constructor([57]).entries()],[[0,57]]);var arr=new constructor([6,7,8]);var iterator=arr.entries();assert.deepEqual(iterator.next(),{value:[0,6],done:false});assert.deepEqual(iterator.next(),{value:[1,7],done:false});assert.deepEqual(iterator.next(),{value:[2,8],done:false});assert.deepEqual(iterator.next(),{value:undefined,done:true});var entries=otherGlobal[constructor.name].prototype.entries;assert.deepEqual([...entries.call(new constructor([30,24]))],[new otherGlobal.Array(0,30),new otherGlobal.Array(1,24)]);arr=new (otherGlobal[constructor.name])([50,33]);assert.sameValue([...constructor.prototype.entries.call(arr)].toString(),\"0,50,1,33\");var invalidReceivers=[undefined,null,1,false,\"\",Symbol(),[],{},/./,new Proxy(new constructor(),{})];invalidReceivers.forEach(invalidReceiver=>{assert.throws(TypeError,()=>{constructor.prototype.entries.call(invalidReceiver);},\"Assert that entries fails if this value is not a TypedArray\");});}"

elab "walkExample%" : term => do
  let .ok ts := lex source | throwError "synthetic iteration lexer rejected the source"
  let some p := parse ts | throwError "synthetic iteration parser rejected the tokens"
  return Lean.toExpr (ts,p)

def exampleInput : JsProof.Test262.Runtime.Tokens × Program := walkExample%
example : lex source = .ok exampleInput.1 := by kernel_rfl
example : parse exampleInput.1 = some exampleInput.2 := by kernel_rfl
theorem walked0 : layoutOk exampleInput.2 = true := by kernel_rfl
theorem walked1 : sampleAt exampleInput.2 0 = true := by kernel_rfl
theorem walked2 : sampleAt exampleInput.2 1 = true := by kernel_rfl
theorem walked3 : sampleAt exampleInput.2 2 = true := by kernel_rfl
theorem walked4 : sampleAt exampleInput.2 3 = true := by kernel_rfl
theorem walked5 : live exampleInput.2 = true := by kernel_rfl
theorem walked6 : stepAt exampleInput.2 0 = true := by kernel_rfl
theorem walked7 : stepAt exampleInput.2 1 = true := by kernel_rfl
theorem walked8 : stepAt exampleInput.2 2 = true := by kernel_rfl
theorem walked9 : stepAt exampleInput.2 3 = true := by kernel_rfl
theorem walked10 : outbound exampleInput.2 = true := by kernel_rfl
theorem walked11 : inbound exampleInput.2 = true := by kernel_rfl
theorem evaluated : approved exampleInput.2 = true :=
  assembled walked0 walked1 walked2 walked3 walked4 walked5 walked6 walked7 walked8 walked9 walked10 walked11


end JsProof.Test262.SmTypedWalk.Tests

#print axioms JsProof.Test262.SmTypedWalk.Input
#print axioms JsProof.Test262.SmTypedWalk.Input.size
#print axioms JsProof.Test262.SmTypedWalk.Input.values
#print axioms JsProof.Test262.SmTypedWalk.Input.length
#print axioms JsProof.Test262.SmTypedWalk.checkInput
#print axioms JsProof.Test262.SmTypedWalk.Checked
#print axioms JsProof.Test262.SmTypedWalk.input_iff
#print axioms JsProof.Test262.SmTypedWalk.peer
#print axioms JsProof.Test262.SmTypedWalk.mapped
#print axioms JsProof.Test262.SmTypedWalk.peer_mem
#print axioms JsProof.Test262.SmTypedWalk.Allocated
#print axioms JsProof.Test262.SmTypedWalk.prepared
#print axioms JsProof.Test262.SmTypedWalk.Created
#print axioms JsProof.Test262.SmTypedWalk.created
#print axioms JsProof.Test262.SmTypedWalk.Backed
#print axioms JsProof.Test262.SmTypedWalk.Created.backed
#print axioms JsProof.Test262.SmTypedWalk.valueOf
#print axioms JsProof.Test262.SmTypedWalk.Inspected
#print axioms JsProof.Test262.SmTypedWalk.inspected
#print axioms JsProof.Test262.SmTypedWalk.Seen
#print axioms JsProof.Test262.SmTypedWalk.allObserved
#print axioms JsProof.Test262.SmTypedWalk.AllSteps
#print axioms JsProof.Test262.SmTypedWalk.allSteps
#print axioms JsProof.Test262.SmTypedWalk.Walk
#print axioms JsProof.Test262.SmTypedWalk.walked
#print axioms JsProof.Test262.SmTypedWalk.label
#print axioms JsProof.Test262.SmTypedWalk.id
#print axioms JsProof.Test262.SmTypedWalk.functions
#print axioms JsProof.Test262.SmTypedWalk.dispatch
#print axioms JsProof.Test262.SmTypedWalk.Access
#print axioms JsProof.Test262.SmTypedWalk.Alias
#print axioms JsProof.Test262.SmTypedWalk.selected
#print axioms JsProof.Test262.SmTypedWalk.Surface
#print axioms JsProof.Test262.SmTypedWalk.surface
#print axioms JsProof.Test262.SmTypedWalk.first
#print axioms JsProof.Test262.SmTypedWalk.proxyId
#print axioms JsProof.Test262.SmTypedWalk.handlerId
#print axioms JsProof.Test262.SmTypedWalk.candidates
#print axioms JsProof.Test262.SmTypedWalk.store
#print axioms JsProof.Test262.SmTypedWalk.links
#print axioms JsProof.Test262.SmTypedWalk.fails
#print axioms JsProof.Test262.SmTypedWalk.all_fail
#print axioms JsProof.Test262.SmTypedWalk.callbackSurface
#print axioms JsProof.Test262.SmTypedWalk.Rejected
#print axioms JsProof.Test262.SmTypedWalk.empty_ok
#print axioms JsProof.Test262.SmTypedWalk.rejected
#print axioms JsProof.Test262.SmTypedWalk.Term
#print axioms JsProof.Test262.SmTypedWalk.element
#print axioms JsProof.Test262.SmTypedWalk.names
#print axioms JsProof.Test262.SmTypedWalk.initialUnit
#print axioms JsProof.Test262.SmTypedWalk.result_fields
#print axioms JsProof.Test262.SmTypedWalk.result
#print axioms JsProof.Test262.SmTypedWalk.array
#print axioms JsProof.Test262.SmTypedWalk.checked
#print axioms JsProof.Test262.SmTypedWalk.Deep
#print axioms JsProof.Test262.SmTypedWalk.present
#print axioms JsProof.Test262.SmTypedWalk.checked_iff
#print axioms JsProof.Test262.SmTypedWalk.manual
#print axioms JsProof.Test262.SmTypedWalk.Manual
#print axioms JsProof.Test262.SmTypedWalk.Manual.holds
#print axioms JsProof.Test262.SmTypedWalk.manual_iff
#print axioms JsProof.Test262.SmTypedWalk.numbers
#print axioms JsProof.Test262.SmTypedWalk.numbers_values
#print axioms JsProof.Test262.SmTypedWalk.render
#print axioms JsProof.Test262.SmTypedWalk.printCell
#print axioms JsProof.Test262.SmTypedWalk.print_ok
#print axioms JsProof.Test262.SmTypedWalk.printable
#print axioms JsProof.Test262.SmTypedWalk.printed
#print axioms JsProof.Test262.SmTypedWalk.Rendered
#print axioms JsProof.Test262.SmTypedWalk.rendered
#print axioms JsProof.Test262.SmTypedWalk.spelling
#print axioms JsProof.Test262.SmTypedWalk.toStringOk
#print axioms JsProof.Test262.SmTypedWalk.Stringified
#print axioms JsProof.Test262.SmTypedWalk.stringified_iff
#print axioms JsProof.Test262.SmTypedWalk.Sample
#print axioms JsProof.Test262.SmTypedWalk.Sample.actual
#print axioms JsProof.Test262.SmTypedWalk.Program
#print axioms JsProof.Test262.SmTypedWalk.checkSample
#print axioms JsProof.Test262.SmTypedWalk.Correct
#print axioms JsProof.Test262.SmTypedWalk.sample_iff
#print axioms JsProof.Test262.SmTypedWalk.approved
#print axioms JsProof.Test262.SmTypedWalk.Checks
#print axioms JsProof.Test262.SmTypedWalk.spread_iff
#print axioms JsProof.Test262.SmTypedWalk.checks_iff
#print axioms JsProof.Test262.SmTypedWalk.Task
#print axioms JsProof.Test262.SmTypedWalk.task
#print axioms JsProof.Test262.SmTypedWalk.Runs
#print axioms JsProof.Test262.SmTypedWalk.approved_iff
#print axioms JsProof.Test262.SmTypedWalk.each
#print axioms JsProof.Test262.SmTypedWalk.piece
#print axioms JsProof.Test262.SmTypedWalk.scheme
#print axioms JsProof.Test262.SmTypedWalk.lex
#print axioms JsProof.Test262.SmTypedWalk.Reader
#print axioms JsProof.Test262.SmTypedWalk.kind
#print axioms JsProof.Test262.SmTypedWalk.fields
#print axioms JsProof.Test262.SmTypedWalk.items
#print axioms JsProof.Test262.SmTypedWalk.input
#print axioms JsProof.Test262.SmTypedWalk.row
#print axioms JsProof.Test262.SmTypedWalk.metadata
#print axioms JsProof.Test262.SmTypedWalk.spread
#print axioms JsProof.Test262.SmTypedWalk.next
#print axioms JsProof.Test262.SmTypedWalk.step
#print axioms JsProof.Test262.SmTypedWalk.direct
#print axioms JsProof.Test262.SmTypedWalk.across
#print axioms JsProof.Test262.SmTypedWalk.rejectedCalls
#print axioms JsProof.Test262.SmTypedWalk.parse
#print axioms JsProof.Test262.SmTypedWalk.Pass
#print axioms JsProof.Test262.SmTypedWalk.verified
#print axioms JsProof.Test262.SmTypedWalk.Pass.replay
#print axioms JsProof.Test262.SmTypedWalk.layoutOk
#print axioms JsProof.Test262.SmTypedWalk.inspectAt
#print axioms JsProof.Test262.SmTypedWalk.spreadAt
#print axioms JsProof.Test262.SmTypedWalk.rowAt
#print axioms JsProof.Test262.SmTypedWalk.all_spreads
#print axioms JsProof.Test262.SmTypedWalk.three_rows
#print axioms JsProof.Test262.SmTypedWalk.all_rows
#print axioms JsProof.Test262.SmTypedWalk.sampleAt
#print axioms JsProof.Test262.SmTypedWalk.live
#print axioms JsProof.Test262.SmTypedWalk.stepAt
#print axioms JsProof.Test262.SmTypedWalk.outbound
#print axioms JsProof.Test262.SmTypedWalk.inbound
#print axioms JsProof.Test262.SmTypedWalk.assembled
#print axioms JsProof.Test262.SmTypedWalk.Tests.walked0
#print axioms JsProof.Test262.SmTypedWalk.Tests.walked1
#print axioms JsProof.Test262.SmTypedWalk.Tests.walked2
#print axioms JsProof.Test262.SmTypedWalk.Tests.walked3
#print axioms JsProof.Test262.SmTypedWalk.Tests.walked4
#print axioms JsProof.Test262.SmTypedWalk.Tests.walked5
#print axioms JsProof.Test262.SmTypedWalk.Tests.walked6
#print axioms JsProof.Test262.SmTypedWalk.Tests.walked7
#print axioms JsProof.Test262.SmTypedWalk.Tests.walked8
#print axioms JsProof.Test262.SmTypedWalk.Tests.walked9
#print axioms JsProof.Test262.SmTypedWalk.Tests.walked10
#print axioms JsProof.Test262.SmTypedWalk.Tests.walked11
#print axioms JsProof.Test262.SmTypedWalk.Tests.evaluated
