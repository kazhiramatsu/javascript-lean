import Test262SmTypedSorted
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedSorted.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : (piece true '`' (JsProof.bytes "Mismatch at index=${i}, length=${length+1}`")).isSome
    = false := by kernel_rfl
example : inspect "function SortedAscending(length){var array=new Int32Array(length);for(var i=0;i<length;++i)array[i]=i+1;array.sort((x,y)\n=>x-y);for(var i=0;i<length;++i)assert.sameValue(i+1,array[i],`Mismatch at index=${i}, length=${length}`);}for(var i=0;i<3;++i)SortedAscending(i);" = none := by kernel_rfl
example (le : Bool) :
    ∃ s t, Row true 255 le s t := row true (by decide) le
example (le : Bool) :
    ∃ a b c d, Row false 0 le a b ∧ Row true 0 le c d :=
  Runs.sorted (p:=⟨256,256⟩) (approved_iff.mp (by kernel_rfl)) le (by decide) (by decide)
example : triangle 256 + triangle 256 = 65280 := by kernel_rfl

example : inspect "function SortedAscending(length){var array=new Int32Array(length);for(var i=0;i<length;++i)array[i]=i+1;array.sort((x,y)=>x-y);for(var i=0;i<length;++i)assert.sameValue(i+1,array[i],`Mismatch at index=${i}, length=${length}`);}for(var i=0;i<3;++i)SortedAscending(i);function SortedDescending(length){var array=new Int32Array(length);for(var i=0;i<length;++i)array[i]=length-i;array.sort((x,y)=>x-y);for(var i=0;i<length;++i)assert.sameValue(i+1,array[i],`Mismatch at index=${i}, length=${length}`);}for(var i=0;i<4;++i)SortedDescending(i);" = some true := by kernel_rfl
example : inspect "function SortedAscending(length){var array=new Int32Array(length);for(var i=0;i<length;++i)array[i]=i+1;array.sort((x,y)=>x-y);for(var i=0;i<length;++i)assert.sameValue(i+1,array[i],`Mismatch at index=${i}, length=${length}`);}for(var i=0;i<257;++i)SortedAscending(i);function SortedDescending(length){var array=new Int32Array(length);for(var i=0;i<length;++i)array[i]=length-i;array.sort((x,y)=>x-y);for(var i=0;i<length;++i)assert.sameValue(i+1,array[i],`Mismatch at index=${i}, length=${length}`);}for(var i=0;i<4;++i)SortedDescending(i);" = some false := by kernel_rfl
example : inspect "function SortedAscending(length){var array=new Int32Array(length);for(var i=0;i<length;++i)array[i]=i+1;array.sort((x,y)=>x-y);for(var i=0;i<length;++i)assert.sameValue(i+1,array[i],`Mismatch at index=${i}, length=${length}`);}for(var i=0;i<3;++i)SortedAscending(i);function SortedDescending(length){var array=new Int32Array(length);for(var i=0;i<length;++i)array[i]=i-length;array.sort((x,y)=>x-y);for(var i=0;i<length;++i)assert.sameValue(i+1,array[i],`Mismatch at index=${i}, length=${length}`);}for(var i=0;i<4;++i)SortedDescending(i);" = none := by kernel_rfl

end JsProof.Test262.SmTypedSorted.Tests

#print axioms JsProof.Test262.SmTypedSorted.check
#print axioms JsProof.Test262.SmTypedSorted.block128_128
#print axioms JsProof.Test262.SmTypedSorted.digit
#print axioms JsProof.Test262.SmTypedSorted.Small
#print axioms JsProof.Test262.SmTypedSorted.stored
#print axioms JsProof.Test262.SmTypedSorted.decimal
#print axioms JsProof.Test262.SmTypedSorted.grade
#print axioms JsProof.Test262.SmTypedSorted.diff
#print axioms JsProof.Test262.SmTypedSorted.cmp
#print axioms JsProof.Test262.SmTypedSorted.bounded
#print axioms JsProof.Test262.SmTypedSorted.sign_of_difference
#print axioms JsProof.Test262.SmTypedSorted.difference
#print axioms JsProof.Test262.SmTypedSorted.agreement
#print axioms JsProof.Test262.SmTypedSorted.complete
#print axioms JsProof.Test262.SmTypedSorted.rising
#print axioms JsProof.Test262.SmTypedSorted.falling
#print axioms JsProof.Test262.SmTypedSorted.initial
#print axioms JsProof.Test262.SmTypedSorted.asc_size
#print axioms JsProof.Test262.SmTypedSorted.size
#print axioms JsProof.Test262.SmTypedSorted.asc_small
#print axioms JsProof.Test262.SmTypedSorted.desc_small
#print axioms JsProof.Test262.SmTypedSorted.small
#print axioms JsProof.Test262.SmTypedSorted.asc_index
#print axioms JsProof.Test262.SmTypedSorted.desc_index
#print axioms JsProof.Test262.SmTypedSorted.asc_sort
#print axioms JsProof.Test262.SmTypedSorted.largest
#print axioms JsProof.Test262.SmTypedSorted.desc_sort
#print axioms JsProof.Test262.SmTypedSorted.ordered
#print axioms JsProof.Test262.SmTypedSorted.indexValue
#print axioms JsProof.Test262.SmTypedSorted.positions
#print axioms JsProof.Test262.SmTypedSorted.digits
#print axioms JsProof.Test262.SmTypedSorted.render
#print axioms JsProof.Test262.SmTypedSorted.message
#print axioms JsProof.Test262.SmTypedSorted.interpolate
#print axioms JsProof.Test262.SmTypedSorted.Assertion
#print axioms JsProof.Test262.SmTypedSorted.observed
#print axioms JsProof.Test262.SmTypedSorted.Row
#print axioms JsProof.Test262.SmTypedSorted.row
#print axioms JsProof.Test262.SmTypedSorted.triangle
#print axioms JsProof.Test262.SmTypedSorted.Series
#print axioms JsProof.Test262.SmTypedSorted.series
#print axioms JsProof.Test262.SmTypedSorted.Series.count
#print axioms JsProof.Test262.SmTypedSorted.Series.each
#print axioms JsProof.Test262.SmTypedSorted.total
#print axioms JsProof.Test262.SmTypedSorted.literal
#print axioms JsProof.Test262.SmTypedSorted.consume
#print axioms JsProof.Test262.SmTypedSorted.consumed
#print axioms JsProof.Test262.SmTypedSorted.piece
#print axioms JsProof.Test262.SmTypedSorted.scheme
#print axioms JsProof.Test262.SmTypedSorted.lex
#print axioms JsProof.Test262.SmTypedSorted.loop
#print axioms JsProof.Test262.SmTypedSorted.next
#print axioms JsProof.Test262.SmTypedSorted.indices
#print axioms JsProof.Test262.SmTypedSorted.body
#print axioms JsProof.Test262.SmTypedSorted.Program
#print axioms JsProof.Test262.SmTypedSorted.parse
#print axioms JsProof.Test262.SmTypedSorted.approved
#print axioms JsProof.Test262.SmTypedSorted.Runs
#print axioms JsProof.Test262.SmTypedSorted.approved_iff
#print axioms JsProof.Test262.SmTypedSorted.Runs.sorted
#print axioms JsProof.Test262.SmTypedSorted.Pass
#print axioms JsProof.Test262.SmTypedSorted.verified
#print axioms JsProof.Test262.SmTypedSorted.Pass.replay
