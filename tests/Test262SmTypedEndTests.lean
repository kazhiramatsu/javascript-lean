import Test262SmTypedEnd
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedEnd.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

def source := "function checkResult(actual,expected){assert.sameValue(actual.value,expected.value);assert.sameValue(actual.done,expected.done);}var iteratorFunction=Uint8Array.prototype[Symbol.iterator];var thisGlobal=this;var otherGlobal=$262.createRealm().global;var thisNext=new Uint8Array()[Symbol.iterator]().next\nfor(const constructor of typedArrayConstructors){assert.sameValue(new constructor()[Symbol.iterator]().next,thisNext);var globals=[[thisGlobal,thisGlobal],[thisGlobal,otherGlobal],[otherGlobal,otherGlobal],[otherGlobal,thisGlobal],];for(const [arrayGlobal,bufferGlobal] of globals){var arr,buffer,iterator; function arrayBufferIterator(){var byteLength=2*constructor.BYTES_PER_ELEMENT; var buf=new bufferGlobal.ArrayBuffer(byteLength);var tarray=new arrayGlobal[constructor.name](buf); tarray[0]=5;tarray[1]=7;return [tarray,buf,Reflect.apply(iteratorFunction,tarray,[])];}[arr,buffer,iterator]=arrayBufferIterator();checkResult(thisNext.call(iterator),{value:5,done:false});checkResult(thisNext.call(iterator),{value:7,done:false});checkResult(thisNext.call(iterator),{value:undefined,done:true});bufferGlobal.$262.detachArrayBuffer(buffer);checkResult(thisNext.call(iterator),{value:undefined,done:true});[arr,buffer,iterator]=arrayBufferIterator();checkResult(thisNext.call(iterator),{value:5,done:false});checkResult(thisNext.call(iterator),{value:7,done:false});bufferGlobal.$262.detachArrayBuffer(buffer);assert.throws(TypeError,()=>thisNext.call(iterator));[arr,buffer,iterator]=arrayBufferIterator();checkResult(thisNext.call(iterator),{value:5,done:false});bufferGlobal.$262.detachArrayBuffer(buffer);assert.throws(TypeError,()=>thisNext.call(iterator));}}"

elab "endWalkExample%" : term => do
  let .ok ts := lex source | throwError "unsupported synthetic token"
  let some p := parse ts | throwError "invalid synthetic traversal"
  return Lean.toExpr (ts,p)

def demo : JsProof.Test262.Runtime.Tokens × Program := endWalkExample%
example : lex source = .ok demo.1 := by kernel_rfl
example : parse demo.1 = some demo.2 := by kernel_rfl
example : approved demo.2 = true := by kernel_rfl
example : approved {demo.2 with count:=3} = false := by kernel_rfl
example : approved {demo.2 with first:=5,second:=127} = false := by kernel_rfl
example : approved {demo.2 with full:=demo.2.completed} = false := by kernel_rfl
example : approved {demo.2 with partialRun:=demo.2.full} = false := by kernel_rfl
example : approved {demo.2 with completed:=demo.2.both} = false := by kernel_rfl
example : approved {demo.2 with completed:=demo.2.both ++ [expectEnd,⟨none,false⟩]} = false := by kernel_rfl
example : approved {demo.2 with first:=128} = false := by kernel_rfl
example : checked [] = none := by kernel_rfl
example : interrupted [⟨.word "assert",false⟩,⟨.dot,false⟩,⟨.word "throws",false⟩,
    ⟨.lp,false⟩,⟨.word "TypeError",false⟩,⟨.comma,false⟩,⟨.lp,false⟩,⟨.rp,false⟩,
    ⟨.arrow,true⟩] = none := by kernel_rfl
example : pairs routes [⟨.lb,false⟩,⟨.word "otherGlobal",false⟩] = none := by kernel_rfl
example : AsyncFromSync.finish [⟨.word "for",false⟩] = none := by kernel_rfl
example : (SmTypedLoop.drain (routes.map Route.value)).isSome = true := by kernel_rfl



end JsProof.Test262.SmTypedEnd.Tests

#print axioms JsProof.Test262.SmTypedEnd.allocation
#print axioms JsProof.Test262.SmTypedEnd.Allocated
#print axioms JsProof.Test262.SmTypedEnd.allocated
#print axioms JsProof.Test262.SmTypedEnd.place
#print axioms JsProof.Test262.SmTypedEnd.memory
#print axioms JsProof.Test262.SmTypedEnd.Assigned
#print axioms JsProof.Test262.SmTypedEnd.Wrote
#print axioms JsProof.Test262.SmTypedEnd.wrote
#print axioms JsProof.Test262.SmTypedEnd.Initialized
#print axioms JsProof.Test262.SmTypedEnd.initialized
#print axioms JsProof.Test262.SmTypedEnd.Open
#print axioms JsProof.Test262.SmTypedEnd.Open.after
#print axioms JsProof.Test262.SmTypedEnd.stop_after
#print axioms JsProof.Test262.SmTypedEnd.detached
#print axioms JsProof.Test262.SmTypedEnd.open_error_iff
#print axioms JsProof.Test262.SmTypedEnd.Open.interrupted
#print axioms JsProof.Test262.SmTypedEnd.at_length
#print axioms JsProof.Test262.SmTypedEnd.closed
#print axioms JsProof.Test262.SmTypedEnd.exclusive
#print axioms JsProof.Test262.SmTypedEnd.cursor
#print axioms JsProof.Test262.SmTypedEnd.BeforeDone
#print axioms JsProof.Test262.SmTypedEnd.AfterDone
#print axioms JsProof.Test262.SmTypedEnd.before_done
#print axioms JsProof.Test262.SmTypedEnd.after_done
#print axioms JsProof.Test262.SmTypedEnd.Scenario
#print axioms JsProof.Test262.SmTypedEnd.scenario
#print axioms JsProof.Test262.SmTypedEnd.traverse
#print axioms JsProof.Test262.SmTypedEnd.readAll
#print axioms JsProof.Test262.SmTypedEnd.Destructure
#print axioms JsProof.Test262.SmTypedEnd.destructured
#print axioms JsProof.Test262.SmTypedEnd.bind
#print axioms JsProof.Test262.SmTypedEnd.Bound
#print axioms JsProof.Test262.SmTypedEnd.bound
#print axioms JsProof.Test262.SmTypedEnd.Route
#print axioms JsProof.Test262.SmTypedEnd.here
#print axioms JsProof.Test262.SmTypedEnd.there
#print axioms JsProof.Test262.SmTypedEnd.realm
#print axioms JsProof.Test262.SmTypedEnd.Route.fields
#print axioms JsProof.Test262.SmTypedEnd.routes
#print axioms JsProof.Test262.SmTypedEnd.Route.value
#print axioms JsProof.Test262.SmTypedEnd.assignment
#print axioms JsProof.Test262.SmTypedEnd.pair_bound
#print axioms JsProof.Test262.SmTypedEnd.all_routes
#print axioms JsProof.Test262.SmTypedEnd.separate
#print axioms JsProof.Test262.SmTypedEnd.destructuring
#print axioms JsProof.Test262.SmTypedEnd.literal
#print axioms JsProof.Test262.SmTypedEnd.intrinsic
#print axioms JsProof.Test262.SmTypedEnd.args
#print axioms JsProof.Test262.SmTypedEnd.owner
#print axioms JsProof.Test262.SmTypedEnd.readArgs
#print axioms JsProof.Test262.SmTypedEnd.enabled
#print axioms JsProof.Test262.SmTypedEnd.Applied
#print axioms JsProof.Test262.SmTypedEnd.applied
#print axioms JsProof.Test262.SmTypedEnd.identity
#print axioms JsProof.Test262.SmTypedEnd.Receiver
#print axioms JsProof.Test262.SmTypedEnd.receiver
#print axioms JsProof.Test262.SmTypedEnd.slots
#print axioms JsProof.Test262.SmTypedEnd.storage
#print axioms JsProof.Test262.SmTypedEnd.creator
#print axioms JsProof.Test262.SmTypedEnd.ownerPair
#print axioms JsProof.Test262.SmTypedEnd.Selected
#print axioms JsProof.Test262.SmTypedEnd.selected
#print axioms JsProof.Test262.SmTypedEnd.Expect
#print axioms JsProof.Test262.SmTypedEnd.expectValue
#print axioms JsProof.Test262.SmTypedEnd.expectEnd
#print axioms JsProof.Test262.SmTypedEnd.Expect.item
#print axioms JsProof.Test262.SmTypedEnd.Program
#print axioms JsProof.Test262.SmTypedEnd.Program.x
#print axioms JsProof.Test262.SmTypedEnd.Program.y
#print axioms JsProof.Test262.SmTypedEnd.Program.entries
#print axioms JsProof.Test262.SmTypedEnd.Program.firstOnly
#print axioms JsProof.Test262.SmTypedEnd.Program.both
#print axioms JsProof.Test262.SmTypedEnd.Program.all
#print axioms JsProof.Test262.SmTypedEnd.approved
#print axioms JsProof.Test262.SmTypedEnd.Compared
#print axioms JsProof.Test262.SmTypedEnd.ComparedAll
#print axioms JsProof.Test262.SmTypedEnd.compared
#print axioms JsProof.Test262.SmTypedEnd.Checks
#print axioms JsProof.Test262.SmTypedEnd.checks_iff
#print axioms JsProof.Test262.SmTypedEnd.Exercise
#print axioms JsProof.Test262.SmTypedEnd.exercise
#print axioms JsProof.Test262.SmTypedEnd.Asserted
#print axioms JsProof.Test262.SmTypedEnd.compared_value
#print axioms JsProof.Test262.SmTypedEnd.compared_end
#print axioms JsProof.Test262.SmTypedEnd.CheckedNext
#print axioms JsProof.Test262.SmTypedEnd.LastTwo
#print axioms JsProof.Test262.SmTypedEnd.Completed
#print axioms JsProof.Test262.SmTypedEnd.Interrupted
#print axioms JsProof.Test262.SmTypedEnd.Observed
#print axioms JsProof.Test262.SmTypedEnd.feedback
#print axioms JsProof.Test262.SmTypedEnd.Entered
#print axioms JsProof.Test262.SmTypedEnd.Outer
#print axioms JsProof.Test262.SmTypedEnd.Runs
#print axioms JsProof.Test262.SmTypedEnd.two
#print axioms JsProof.Test262.SmTypedEnd.enter
#print axioms JsProof.Test262.SmTypedEnd.executed
#print axioms JsProof.Test262.SmTypedEnd.approved_iff
#print axioms JsProof.Test262.SmTypedEnd.each
#print axioms JsProof.Test262.SmTypedEnd.lex
#print axioms JsProof.Test262.SmTypedEnd.piece
#print axioms JsProof.Test262.SmTypedEnd.scheme
#print axioms JsProof.Test262.SmTypedEnd.comparison
#print axioms JsProof.Test262.SmTypedEnd.prelude
#print axioms JsProof.Test262.SmTypedEnd.globalName
#print axioms JsProof.Test262.SmTypedEnd.pairs
#print axioms JsProof.Test262.SmTypedEnd.iteration
#print axioms JsProof.Test262.SmTypedEnd.again
#print axioms JsProof.Test262.SmTypedEnd.detach
#print axioms JsProof.Test262.SmTypedEnd.invoke
#print axioms JsProof.Test262.SmTypedEnd.checked
#print axioms JsProof.Test262.SmTypedEnd.interrupted
#print axioms JsProof.Test262.SmTypedEnd.parse
#print axioms JsProof.Test262.SmTypedEnd.Pass
#print axioms JsProof.Test262.SmTypedEnd.verified
#print axioms JsProof.Test262.SmTypedEnd.Pass.replay
