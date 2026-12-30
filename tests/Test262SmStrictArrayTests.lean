import Test262SmStrictArray
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmStrictArray.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : SmStrictBehavior.test (fun request =>
    if request.code == GeneratorMeta.ascii "ok" then none else some false)
    ⟨GeneratorMeta.ascii "ok",.raises,.raises⟩ = some false := by kernel_rfl
example : image ⟨true,⟨true,[some 9,some 1,none,some 7],3,.fixed⟩,.unshift,[5],true⟩ =
    [some 9,some 1,none,some 7,some 7] := by kernel_rfl
example : lengthField ⟨false,⟨false,[some 9,some 1,none,some 7],3,.fixed⟩,.unshift,[5],false⟩ =
    .fresh (GeneratorMeta.num 4) := by kernel_rfl

example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();a.sort()',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[30,10,20];Object.defineProperty(a,0,{writable:false});return a;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=ogap();Array.prototype.sort.call(o)',raisesException(TypeError),raisesException(TypeError)),true);function ogap(){var o={0:30,1:10,2:20,length:3};Object.defineProperty(o,0,{writable:false});return o;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();a.pop()',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[4,8,7];Object.defineProperty(a,2,{configurable:false});return a;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=ogap();Array.prototype.pop.call(o)',raisesException(TypeError),raisesException(TypeError)),true);function ogap(){var o={0:4,1:8,2:7,length:3};Object.defineProperty(o,2,{configurable:false});return o;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();a.reverse()',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[4,8,7];Object.defineProperty(a,0,{writable:false});return a;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();[a.reverse(),a]',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[7,5,,6];Object.defineProperty(a,1,{configurable:false});return a;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=ogap();Array.prototype.reverse.call(o)',raisesException(TypeError),raisesException(TypeError)),true);function ogap(){var o={0:4,1:8,2:7,length:3};Object.defineProperty(o,0,{writable:false});return o;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=ogap();[Array.prototype.reverse.call(o),o]',raisesException(TypeError),raisesException(TypeError)),true);function ogap(){var o={0:7,1:5,3:6,length:4};Object.defineProperty(o,1,{configurable:false});return o;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();a.splice(0,1)',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[4,8,7];Object.defineProperty(a,0,{writable:false});return a;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();[a.splice(0,1),a]',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[7,5,,6];Object.defineProperty(a,1,{configurable:false});return a;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=ogap();Array.prototype.splice.call(o,0,1)',raisesException(TypeError),raisesException(TypeError)),true);function ogap(){var o={0:4,1:8,2:7,length:3};Object.defineProperty(o,0,{writable:false});return o;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=ogap();[Array.prototype.splice.call(o,0,1),o]',raisesException(TypeError),raisesException(TypeError)),true);function ogap(){var o={0:7,1:5,3:6,length:4};Object.defineProperty(o,1,{configurable:false});return o;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();a.shift()',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[4,8,7];Object.defineProperty(a,0,{writable:false});return a;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();[a.shift(),a]',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[7,5,,6];Object.defineProperty(a,1,{configurable:false});return a;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=ogap();Array.prototype.shift.call(o)',raisesException(TypeError),raisesException(TypeError)),true);function ogap(){var o={0:4,1:8,2:7,length:3};Object.defineProperty(o,0,{writable:false});return o;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=ogap();[Array.prototype.shift.call(o),o]',raisesException(TypeError),raisesException(TypeError)),true);function ogap(){var o={0:7,1:5,3:6,length:4};Object.defineProperty(o,1,{configurable:false});return o;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();a.unshift(5,6)',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[4,8,7];Object.defineProperty(a,0,{writable:false});return a;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();[a.unshift(2),a]',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[7,5,,6];Object.defineProperty(a,3,{configurable:false});return a;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=ogap();Array.prototype.unshift.call(o,5,6)',raisesException(TypeError),raisesException(TypeError)),true);function ogap(){var o={0:4,1:8,2:7,length:3};Object.defineProperty(o,0,{writable:false});return o;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=ogap();[Array.prototype.unshift.call(o,2),o]',raisesException(TypeError),raisesException(TypeError)),true);function ogap(){var o={0:7,1:5,3:6,length:4};Object.defineProperty(o,3,{configurable:false});return o;}" = some true := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();a.pop()',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[4,8,7];Object.defineProperty(a,0,{configurable:false});return a;}" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();a.pop()',returns(7),raisesException(TypeError)),true);function arr(){var a=[4,8,7];Object.defineProperty(a,2,{configurable:false});return a;}" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();[a.reverse(),a]',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[7,5,,6];Object.defineProperty(a,3,{configurable:false});return a;}" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();[a.reverse(2),a]',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[7,5,,6];Object.defineProperty(a,1,{configurable:false});return a;}" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=ogap();[Array.prototype.splice.call(a,0,1),o]',raisesException(TypeError),raisesException(TypeError)),true);function ogap(){var o={0:7,1:5,3:6,length:4};Object.defineProperty(o,1,{configurable:false});return o;}" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=ogap();[Array.prototype.splice.call(o,0,1),o]',raisesException(TypeError),raisesException(TypeError)),true);function ogap(){var o={0:7,1:5,3:6,length:2};Object.defineProperty(o,1,{configurable:false});return o;}" = none := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var o=ogap();[Array.prototype.splice.call(o,0,1),o]',raisesException(TypeError),raisesException(TypeError)),true);function ogap(){var o={0:7,1:5,3:6,length:4};Object.defineProperty(o,2,{configurable:false});return o;}" = none := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();a.pop()',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[4,8,7];Object.defineProperty(a,2,{configurable:false});return\na;}" = none := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();a.pop(); a',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[4,8,7];Object.defineProperty(a,2,{configurable:false});return a;}" = some false := by kernel_rfl
example : inspect "assert.sameValue(testLenientAndStrict('var a=arr();a.pop()',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[4,8,7];Object.defineProperty(a,2,{configurable:false});return a;}assert.sameValue(testLenientAndStrict('var a=arr();a.pop()',raisesException(TypeError),raisesException(TypeError)),true);function arr(){var a=[4,8,7];Object.defineProperty(a,2,{configurable:false});return a;}" = none := by kernel_rfl
example : inspect "" = some false := by kernel_rfl

end JsProof.Test262.SmStrictArray.Tests

#print axioms JsProof.Test262.SmStrictBehavior.Want
#print axioms JsProof.Test262.SmStrictBehavior.Want.test
#print axioms JsProof.Test262.SmStrictBehavior.Want.failed
#print axioms JsProof.Test262.SmStrictBehavior.thrown
#print axioms JsProof.Test262.SmStrictBehavior.Row
#print axioms JsProof.Test262.SmStrictBehavior.Request
#print axioms JsProof.Test262.SmStrictBehavior.Row.tight
#print axioms JsProof.Test262.SmStrictBehavior.Row.loose
#print axioms JsProof.Test262.SmStrictBehavior.arg
#print axioms JsProof.Test262.SmStrictBehavior.expectation
#print axioms JsProof.Test262.SmStrictBehavior.row
#print axioms JsProof.Test262.SmStrictBehavior.has
#print axioms JsProof.Test262.SmStrictBehavior.TypeChecked
#print axioms JsProof.Test262.SmStrictBehavior.caught
#print axioms JsProof.Test262.SmStrictBehavior.Probe
#print axioms JsProof.Test262.SmStrictBehavior.test
#print axioms JsProof.Test262.SmStrictBehavior.both
#print axioms JsProof.Test262.SmStrictBehavior.matchesBoth
#print axioms JsProof.Test262.SmStrictBehavior.matches_iff
#print axioms JsProof.Test262.SmStrictBehavior.Seen
#print axioms JsProof.Test262.SmStrictBehavior.observed
#print axioms JsProof.Test262.SmStrictBehavior.preserved
#print axioms JsProof.Test262.SmStrictBehavior.Pair
#print axioms JsProof.Test262.SmStrictBehavior.pair_iff
#print axioms JsProof.Test262.SmStrictBehavior.Steps
#print axioms JsProof.Test262.SmStrictBehavior.all_iff
#print axioms JsProof.Test262.SmStrictBehavior.checkAll
#print axioms JsProof.Test262.SmStrictBehavior.Verified
#print axioms JsProof.Test262.SmStrictBehavior.verified_iff
#print axioms JsProof.Test262.SmStrictBehavior.Steps.each
#print axioms JsProof.Test262.SmStrictBehavior.count
#print axioms JsProof.Test262.SmStrictBehavior.Steps.observes
#print axioms JsProof.Test262.SmStrictArray.Lock
#print axioms JsProof.Test262.SmStrictArray.Lock.fields
#print axioms JsProof.Test262.SmStrictArray.Cells
#print axioms JsProof.Test262.SmStrictArray.Seed
#print axioms JsProof.Test262.SmStrictArray.Seed.slots
#print axioms JsProof.Test262.SmStrictArray.root
#print axioms JsProof.Test262.SmStrictArray.arrayProto
#print axioms JsProof.Test262.SmStrictArray.source
#print axioms JsProof.Test262.SmStrictArray.Seed.literal
#print axioms JsProof.Test262.SmStrictArray.Seed.prepare
#print axioms JsProof.Test262.SmStrictArray.Seed.Prepared
#print axioms JsProof.Test262.SmStrictArray.prepared_iff
#print axioms JsProof.Test262.SmStrictArray.finishLock
#print axioms JsProof.Test262.SmStrictArray.arrayCells
#print axioms JsProof.Test262.SmStrictArray.objectCells
#print axioms JsProof.Test262.SmStrictArray.define
#print axioms JsProof.Test262.SmStrictArray.setup
#print axioms JsProof.Test262.SmStrictArray.family
#print axioms JsProof.Test262.SmStrictArray.Env
#print axioms JsProof.Test262.SmStrictArray.lookup
#print axioms JsProof.Test262.SmStrictArray.Program
#print axioms JsProof.Test262.SmStrictArray.lex
#print axioms JsProof.Test262.SmStrictArray.scriptRows
#print axioms JsProof.Test262.SmStrictArray.parse
#print axioms JsProof.Test262.SmStrictArray.Method
#print axioms JsProof.Test262.SmStrictArray.Method.name
#print axioms JsProof.Test262.SmStrictArray.readMethod
#print axioms JsProof.Test262.SmStrictArray.methodRoundTrip
#print axioms JsProof.Test262.SmStrictArray.Invocation
#print axioms JsProof.Test262.SmStrictArray.arguments
#print axioms JsProof.Test262.SmStrictArray.more
#print axioms JsProof.Test262.SmStrictArray.callee
#print axioms JsProof.Test262.SmStrictArray.shape
#print axioms JsProof.Test262.SmStrictArray.decoded
#print axioms JsProof.Test262.SmStrictArray.MaybeError
#print axioms JsProof.Test262.SmStrictArray.Memory
#print axioms JsProof.Test262.SmStrictArray.callId
#print axioms JsProof.Test262.SmStrictArray.methodId
#print axioms JsProof.Test262.SmStrictArray.ctor
#print axioms JsProof.Test262.SmStrictArray.getter
#print axioms JsProof.Test262.SmStrictArray.hidden
#print axioms JsProof.Test262.SmStrictArray.fn
#print axioms JsProof.Test262.SmStrictArray.initial
#print axioms JsProof.Test262.SmStrictArray.calls
#print axioms JsProof.Test262.SmStrictArray.access
#print axioms JsProof.Test262.SmStrictArray.Reads
#print axioms JsProof.Test262.SmStrictArray.Resolved
#print axioms JsProof.Test262.SmStrictArray.seen
#print axioms JsProof.Test262.SmStrictArray.seen_iff
#print axioms JsProof.Test262.SmStrictArray.reference
#print axioms JsProof.Test262.SmStrictArray.reference_iff
#print axioms JsProof.Test262.SmStrictArray.fresh
#print axioms JsProof.Test262.SmStrictArray.species
#print axioms JsProof.Test262.SmStrictArray.create_splice
#print axioms JsProof.Test262.SmStrictArray.borrowed_splice
#print axioms JsProof.Test262.SmStrictArray.remember
#print axioms JsProof.Test262.SmStrictArray.denied
#print axioms JsProof.Test262.SmStrictArray.erase
#print axioms JsProof.Test262.SmStrictArray.erased
#print axioms JsProof.Test262.SmStrictArray.borrowed
#print axioms JsProof.Test262.SmStrictArray.written
#print axioms JsProof.Test262.SmStrictArray.resize
#print axioms JsProof.Test262.SmStrictArray.adjust
#print axioms JsProof.Test262.SmStrictArray.exotic
#print axioms JsProof.Test262.SmStrictArray.indexed
#print axioms JsProof.Test262.SmStrictArray.put
#print axioms JsProof.Test262.SmStrictArray.base
#print axioms JsProof.Test262.SmStrictArray.edit
#print axioms JsProof.Test262.SmStrictArray.range
#print axioms JsProof.Test262.SmStrictArray.keyOf
#print axioms JsProof.Test262.SmStrictArray.sorting
#print axioms JsProof.Test262.SmStrictArray.sortNumeric
#print axioms JsProof.Test262.SmStrictArray.Route
#print axioms JsProof.Test262.SmStrictArray.route
#print axioms JsProof.Test262.SmStrictArray.budget
#print axioms JsProof.Test262.SmStrictArray.perform
#print axioms JsProof.Test262.SmStrictArray.Executes
#print axioms JsProof.Test262.SmStrictArray.perform_iff
#print axioms JsProof.Test262.SmStrictArray.deterministic
#print axioms JsProof.Test262.SmStrictArray.run
#print axioms JsProof.Test262.SmStrictArray.Invoked
#print axioms JsProof.Test262.SmStrictArray.invoke_iff
#print axioms JsProof.Test262.SmStrictArray.Invoked.unique
#print axioms JsProof.Test262.SmStrictArray.independent
#print axioms JsProof.Test262.SmStrictArray.edit_prefix
#print axioms JsProof.Test262.SmStrictArray.range_prefix
#print axioms JsProof.Test262.SmStrictArray.image
#print axioms JsProof.Test262.SmStrictArray.lengthField
#print axioms JsProof.Test262.SmStrictArray.entry
#print axioms JsProof.Test262.SmStrictArray.present
#print axioms JsProof.Test262.SmStrictArray.checks
#print axioms JsProof.Test262.SmStrictArray.CellsAt
#print axioms JsProof.Test262.SmStrictArray.cells_iff
#print axioms JsProof.Test262.SmStrictArray.lookupCell
#print axioms JsProof.Test262.SmStrictArray.CellsAt.atIndex
#print axioms JsProof.Test262.SmStrictArray.rejected
#print axioms JsProof.Test262.SmStrictArray.observed
#print axioms JsProof.Test262.SmStrictArray.Captured
#print axioms JsProof.Test262.SmStrictArray.captured_iff
#print axioms JsProof.Test262.SmStrictArray.State
#print axioms JsProof.Test262.SmStrictArray.direct
#print axioms JsProof.Test262.SmStrictArray.Passed
#print axioms JsProof.Test262.SmStrictArray.transfer
#print axioms JsProof.Test262.SmStrictArray.probe
#print axioms JsProof.Test262.SmStrictArray.Checked
#print axioms JsProof.Test262.SmStrictArray.correct
#print axioms JsProof.Test262.SmStrictArray.approved
#print axioms JsProof.Test262.SmStrictArray.Runs
#print axioms JsProof.Test262.SmStrictArray.approved_iff
#print axioms JsProof.Test262.SmStrictArray.effects
#print axioms JsProof.Test262.SmStrictArray.Pass
#print axioms JsProof.Test262.SmStrictArray.verified
#print axioms JsProof.Test262.SmStrictArray.Pass.replay
