import Test262SmTypedOffset
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedOffset.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : approved ⟨1025,1024,1⟩ = true := by kernel_rfl
example : approved ⟨1025,1024,0⟩ = false := by kernel_rfl
example : ¬ Before (mark ⟨.float32,false⟩ 3) (mark ⟨.float32,false⟩ 3) := by
  intro overlap
  exact overlap.elim (fun h => h rfl) (fun h => Nat.not_lt_zero 3 h)
example (c : SmTypedShell.Ctor) (mem : c ∈ SmTypedShell.roster .any) :
    Row 9 c :=
  SmTypedClone.each_iff.mp ((approved_iff (p:=⟨10,9,1⟩)).mp (by kernel_rfl)).all c mem

example : inspect "var sortFunctions=[Int32Array.prototype.sort];var otherGlobal=$262.createRealm().global;sortFunctions.push(otherGlobal.Int32Array.prototype.sort);for(var ctor of anyTypedArrayConstructors){var ab=new ArrayBuffer(5*ctor.BYTES_PER_ELEMENT);var ta=new ctor(ab,ctor.BYTES_PER_ELEMENT,4);var testArray=new ctor(ab,0,1);testArray[0]=1;for(var sortFn of sortFunctions){sortFn.call(ta);assert.sameValue(testArray[0],1);}}" = some true := by kernel_rfl
example : inspect "var sortFunctions=[Int32Array.prototype.sort];var otherGlobal=$262.createRealm().global;sortFunctions.push(otherGlobal.Int32Array.prototype.sort);for(var ctor of anyTypedArrayConstructors){var ab=new ArrayBuffer(4*ctor.BYTES_PER_ELEMENT);var ta=new ctor(ab,ctor.BYTES_PER_ELEMENT,4);var testArray=new ctor(ab,0,1);testArray[0]=1;for(var sortFn of sortFunctions){sortFn.call(ta);assert.sameValue(testArray[0],1);}}" = some false := by kernel_rfl
example : inspect "var sortFunctions=[Int32Array.prototype.sort];var otherGlobal=$262.createRealm().global;sortFunctions.push(otherGlobal.Int32Array.prototype.sort);for(var ctor of anyTypedArrayConstructors){var ab=new ArrayBuffer(5*ctor.BYTES_PER_ELEMENT);var ta=new ctor(ab,ctor.BYTES_PER_ELEMENT,4);var testArray=new ctor(ab,0,1);testArray[0]=1;for(var sortFn of sortFunctions){sortFn.call(testArray);assert.sameValue(testArray[0],1);}}" = none := by kernel_rfl
example : inspect "var sortFunctions=[Int32Array.prototype.sort];var otherGlobal=$262.createRealm().global;sortFunctions.push(otherGlobal.Int32Array.prototype.sort);for(var ctor of anyTypedArrayConstructors){var ab=new ArrayBuffer(5*ctor.BYTES_PER_ELEMENT);var ta=new ctor(ab,1,4);var testArray=new ctor(ab,0,1);testArray[0]=1;for(var sortFn of sortFunctions){sortFn.call(ta);assert.sameValue(testArray[0],1);}}" = none := by kernel_rfl

end JsProof.Test262.SmTypedOffset.Tests

#print axioms JsProof.Test262.SmTypedDense.index256_256
#print axioms JsProof.Test262.SmTypedDense.index512_256
#print axioms JsProof.Test262.SmTypedDense.index768_256
#print axioms JsProof.Test262.SmTypedDense.window
#print axioms JsProof.Test262.SmTypedDense.keyAt
#print axioms JsProof.Test262.SmTypedDense.blank
#print axioms JsProof.Test262.SmTypedDense.size
#print axioms JsProof.Test262.SmTypedDense.found
#print axioms JsProof.Test262.SmTypedDense.Numeric
#print axioms JsProof.Test262.SmTypedDense.numeric
#print axioms JsProof.Test262.SmTypedDense.normal
#print axioms JsProof.Test262.SmTypedDense.kept
#print axioms JsProof.Test262.SmTypedDense.replicated
#print axioms JsProof.Test262.SmTypedDense.zero_read
#print axioms JsProof.Test262.SmTypedDense.initial
#print axioms JsProof.Test262.SmTypedDense.uniform
#print axioms JsProof.Test262.SmTypedDense.primitive
#print axioms JsProof.Test262.SmTypedDense.preserved
#print axioms JsProof.Test262.SmTypedDense.unchanged
#print axioms JsProof.Test262.SmTypedDense.Completed
#print axioms JsProof.Test262.SmTypedDense.sorted
#print axioms JsProof.Test262.SmTypedDense.Completed.reads
#print axioms JsProof.Test262.SmTypedDense.Completed.pure
#print axioms JsProof.Test262.SmTypedOffset.projected
#print axioms JsProof.Test262.SmTypedOffset.view
#print axioms JsProof.Test262.SmTypedOffset.request
#print axioms JsProof.Test262.SmTypedOffset.Region
#print axioms JsProof.Test262.SmTypedOffset.attach
#print axioms JsProof.Test262.SmTypedOffset.baseId
#print axioms JsProof.Test262.SmTypedOffset.Allocation
#print axioms JsProof.Test262.SmTypedOffset.primitive
#print axioms JsProof.Test262.SmTypedOffset.allocated
#print axioms JsProof.Test262.SmTypedOffset.Before
#print axioms JsProof.Test262.SmTypedOffset.start
#print axioms JsProof.Test262.SmTypedOffset.earlier
#print axioms JsProof.Test262.SmTypedOffset.remote
#print axioms JsProof.Test262.SmTypedOffset.front
#print axioms JsProof.Test262.SmTypedOffset.tail
#print axioms JsProof.Test262.SmTypedOffset.tail_zero
#print axioms JsProof.Test262.SmTypedOffset.Marked
#print axioms JsProof.Test262.SmTypedOffset.Checked
#print axioms JsProof.Test262.SmTypedOffset.set
#print axioms JsProof.Test262.SmTypedOffset.Marked.preserved
#print axioms JsProof.Test262.SmTypedOffset.Marked.check
#print axioms JsProof.Test262.SmTypedOffset.Twice
#print axioms JsProof.Test262.SmTypedOffset.twice
#print axioms JsProof.Test262.SmTypedOffset.stamp
#print axioms JsProof.Test262.SmTypedOffset.code
#print axioms JsProof.Test262.SmTypedOffset.sites
#print axioms JsProof.Test262.SmTypedOffset.functions
#print axioms JsProof.Test262.SmTypedOffset.singletonList
#print axioms JsProof.Test262.SmTypedOffset.both
#print axioms JsProof.Test262.SmTypedOffset.Methods
#print axioms JsProof.Test262.SmTypedOffset.listOK
#print axioms JsProof.Test262.SmTypedOffset.methods
#print axioms JsProof.Test262.SmTypedOffset.Selected
#print axioms JsProof.Test262.SmTypedOffset.selected
#print axioms JsProof.Test262.SmTypedOffset.Dispatch
#print axioms JsProof.Test262.SmTypedOffset.dispatch
#print axioms JsProof.Test262.SmTypedOffset.Invocation
#print axioms JsProof.Test262.SmTypedOffset.Inner
#print axioms JsProof.Test262.SmTypedOffset.interleaved
#print axioms JsProof.Test262.SmTypedOffset.supplied
#print axioms JsProof.Test262.SmTypedOffset.lead
#print axioms JsProof.Test262.SmTypedOffset.mark
#print axioms JsProof.Test262.SmTypedOffset.area
#print axioms JsProof.Test262.SmTypedOffset.layout
#print axioms JsProof.Test262.SmTypedOffset.capacity
#print axioms JsProof.Test262.SmTypedOffset.disjoint
#print axioms JsProof.Test262.SmTypedOffset.Shapes
#print axioms JsProof.Test262.SmTypedOffset.shapes
#print axioms JsProof.Test262.SmTypedOffset.Row
#print axioms JsProof.Test262.SmTypedOffset.row
#print axioms JsProof.Test262.SmTypedOffset.lex
#print axioms JsProof.Test262.SmTypedOffset.scheme
#print axioms JsProof.Test262.SmTypedOffset.piece
#print axioms JsProof.Test262.SmTypedOffset.Program
#print axioms JsProof.Test262.SmTypedOffset.sortField
#print axioms JsProof.Test262.SmTypedOffset.widthField
#print axioms JsProof.Test262.SmTypedOffset.parse
#print axioms JsProof.Test262.SmTypedOffset.widths
#print axioms JsProof.Test262.SmTypedOffset.widths_iff
#print axioms JsProof.Test262.SmTypedOffset.approved
#print axioms JsProof.Test262.SmTypedOffset.Runs
#print axioms JsProof.Test262.SmTypedOffset.approved_iff
#print axioms JsProof.Test262.SmTypedOffset.Runs.forEach
#print axioms JsProof.Test262.SmTypedOffset.comparisons
#print axioms JsProof.Test262.SmTypedOffset.counts
#print axioms JsProof.Test262.SmTypedOffset.Pass
#print axioms JsProof.Test262.SmTypedOffset.verified
#print axioms JsProof.Test262.SmTypedOffset.Pass.replay
