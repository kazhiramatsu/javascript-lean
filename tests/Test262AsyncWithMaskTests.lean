import Test262AsyncWithMask
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncWithMask.Tests


def accepts (asyn : Bool) (body : String) : Bool :=
  match lexAll body with
  | .ok ts =>
    match parse ts with
    | some p => check asyn p
    | none => false
  | _ => false

def sample (flag first tail : String) : String :=
  "let count=0;var v=1;globalThis[Symbol.unscopables]={v:" ++ flag ++
  ",};{count++;var callCount=0;async function* ref(x){count++;with(globalThis){" ++
  "count++;assert.sameValue(v," ++ first ++ ");}count++;var v=x;with(globalThis){" ++
  "count++;assert.sameValue(v,10);v=20;}assert.sameValue(v,20);" ++
  "assert.sameValue(globalThis.v,1);callCount=callCount+1;}ref(10).next()" ++ tail ++
  ";count++;}assert.sameValue(count,6);"

def observerText := ".then(()=>{assert.sameValue(callCount,1)}).then($DONE,$DONE)"

theorem delayedCall :
    accepts true (sample "true" "undefined" observerText) = true := by kernel_rfl

theorem earlyCapture :
    accepts true (sample "true" "1" observerText) = false := by kernel_rfl

theorem rejectedUnblocked :
    accepts true (sample "false" "undefined" observerText) = false := by kernel_rfl

theorem wrongMode :
    accepts false (sample "true" "undefined" observerText) = false := by kernel_rfl

theorem unhandled :
    accepts true (sample "true" "undefined" ".then(()=>{assert.sameValue(callCount,1)}).then($DONE)") =
      false := by kernel_rfl

theorem alteredCount :
    accepts true (sample "true" "undefined" ".then(()=>{assert.sameValue(callCount,6)}).then($DONE,$DONE)") =
      false := by kernel_rfl

theorem duplicate :
    accepts true (sample "true" "undefined" observerText ++ "$DONE();") =
      false := by kernel_rfl

theorem missingMask :
    accepts true (sample "true" "undefined" observerText ++ "delete globalThis[Symbol.unscopables];") =
      false := by kernel_rfl

theorem globalPass :
    lookup true (heap true (GeneratorMeta.num 1) none 0) =
      some (.object 0 false,GeneratorMeta.num 1,heap true (GeneratorMeta.num 1) none 0) :=
  pass_through _ _ _

theorem lexicalOwner :
    lookup true (heap true (GeneratorMeta.num 1) (some .undef) 2) =
      some (.frame 0,.undef,heap true (GeneratorMeta.num 1) (some .undef) 2) :=
  local_read _ _ _ _

theorem syncOrder : finalEvents false 1 6 = [.checkedCalls 1,.checkedCount 6] := rfl

theorem asyncOrder : finalEvents true 1 6 = [.checkedCount 6,.checkedCalls 1,.done] := rfl

end JsProof.Test262.AsyncWithMask.Tests

#print axioms JsProof.Test262.AsyncWithMask.Frame
#print axioms JsProof.Test262.AsyncWithMask.Store
#print axioms JsProof.Test262.AsyncWithMask.heap
#print axioms JsProof.Test262.AsyncWithMask.frameLoad
#print axioms JsProof.Test262.AsyncWithMask.withLocal
#print axioms JsProof.Test262.AsyncWithMask.frameStore
#print axioms JsProof.Test262.AsyncWithMask.scope
#print axioms JsProof.Test262.AsyncWithMask.chainFor
#print axioms JsProof.Test262.AsyncWithMask.lookup
#print axioms JsProof.Test262.AsyncWithMask.put
#print axioms JsProof.Test262.AsyncWithMask.direct
#print axioms JsProof.Test262.AsyncWithMask.bump
#print axioms JsProof.Test262.AsyncWithMask.same_object_different_mask
#print axioms JsProof.Test262.AsyncWithMask.pass_through
#print axioms JsProof.Test262.AsyncWithMask.local_read
#print axioms JsProof.Test262.AsyncWithMask.local_write
#print axioms JsProof.Test262.AsyncWithMask.unblocked
#print axioms JsProof.Test262.AsyncWithMask.count_is_lexical
#print axioms JsProof.Test262.AsyncWithMask.visible_helpers
#print axioms JsProof.Test262.AsyncWithMask.flow
#print axioms JsProof.Test262.AsyncWithMask.observations
#print axioms JsProof.Test262.AsyncWithMask.masked
#print axioms JsProof.Test262.AsyncWithMask.no_escape
#print axioms JsProof.Test262.AsyncWithMask.owner_changes
#print axioms JsProof.Test262.AsyncWithMask.scriptBody
#print axioms JsProof.Test262.AsyncWithMask.six_increments
#print axioms JsProof.Test262.AsyncWithMask.Form
#print axioms JsProof.Test262.AsyncWithMask.Program
#print axioms JsProof.Test262.AsyncWithMask.Tag
#print axioms JsProof.Test262.AsyncWithMask.World
#print axioms JsProof.Test262.AsyncWithMask.Event
#print axioms JsProof.Test262.AsyncWithMask.undef
#print axioms JsProof.Test262.AsyncWithMask.fulfilled
#print axioms JsProof.Test262.AsyncWithMask.subscribe
#print axioms JsProof.Test262.AsyncWithMask.react
#print axioms JsProof.Test262.AsyncWithMask.drain
#print axioms JsProof.Test262.AsyncWithMask.deferred
#print axioms JsProof.Test262.AsyncWithMask.before
#print axioms JsProof.Test262.AsyncWithMask.finish
#print axioms JsProof.Test262.AsyncWithMask.finalEvents
#print axioms JsProof.Test262.AsyncWithMask.execute
#print axioms JsProof.Test262.AsyncWithMask.exact_trace
#print axioms JsProof.Test262.AsyncWithMask.run
#print axioms JsProof.Test262.AsyncWithMask.required
#print axioms JsProof.Test262.AsyncWithMask.check
#print axioms JsProof.Test262.AsyncWithMask.comparison_tail
#print axioms JsProof.Test262.AsyncWithMask.equal_observations
#print axioms JsProof.Test262.AsyncWithMask.check_iff
#print axioms JsProof.Test262.AsyncWithMask.check_count
#print axioms JsProof.Test262.AsyncWithMask.Tokens
#print axioms JsProof.Test262.AsyncWithMask.lexAll
#print axioms JsProof.Test262.AsyncWithMask.increment
#print axioms JsProof.Test262.AsyncWithMask.prelude
#print axioms JsProof.Test262.AsyncWithMask.binding
#print axioms JsProof.Test262.AsyncWithMask.asyncStart
#print axioms JsProof.Test262.AsyncWithMask.start
#print axioms JsProof.Test262.AsyncWithMask.same
#print axioms JsProof.Test262.AsyncWithMask.globalV
#print axioms JsProof.Test262.AsyncWithMask.localV
#print axioms JsProof.Test262.AsyncWithMask.argumentsEnd
#print axioms JsProof.Test262.AsyncWithMask.comparison
#print axioms JsProof.Test262.AsyncWithMask.counted
#print axioms JsProof.Test262.AsyncWithMask.withStart
#print axioms JsProof.Test262.AsyncWithMask.nestedStart
#print axioms JsProof.Test262.AsyncWithMask.nestedEnd
#print axioms JsProof.Test262.AsyncWithMask.body
#print axioms JsProof.Test262.AsyncWithMask.observer
#print axioms JsProof.Test262.AsyncWithMask.parse
#print axioms JsProof.Test262.AsyncWithMask.Pass
#print axioms JsProof.Test262.AsyncWithMask.pass
#print axioms JsProof.Test262.AsyncWithMask.Pass.replay
#print axioms JsProof.Test262.AsyncWithMask.Pass.post
#print axioms JsProof.Test262.AsyncWithMask.Pass.async_done
#print axioms JsProof.Test262.AsyncWithMask.Tests.delayedCall
#print axioms JsProof.Test262.AsyncWithMask.Tests.earlyCapture
#print axioms JsProof.Test262.AsyncWithMask.Tests.rejectedUnblocked
#print axioms JsProof.Test262.AsyncWithMask.Tests.wrongMode
#print axioms JsProof.Test262.AsyncWithMask.Tests.unhandled
#print axioms JsProof.Test262.AsyncWithMask.Tests.alteredCount
#print axioms JsProof.Test262.AsyncWithMask.Tests.duplicate
#print axioms JsProof.Test262.AsyncWithMask.Tests.missingMask
#print axioms JsProof.Test262.AsyncWithMask.Tests.globalPass
#print axioms JsProof.Test262.AsyncWithMask.Tests.lexicalOwner
#print axioms JsProof.Test262.AsyncWithMask.Tests.syncOrder
#print axioms JsProof.Test262.AsyncWithMask.Tests.asyncOrder
