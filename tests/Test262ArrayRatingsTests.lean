import Test262ArrayRatings
import Test262Reflexivity

/-!
Independent control inputs and axiom audit for both reducers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRatings
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.ArraySort.Ratings.group_key
#print axioms JsProof.Objects.ArraySort.Ratings.group_map
#print axioms JsProof.Objects.ArraySort.Ratings.bucket_map
#print axioms JsProof.Objects.ArraySort.Ratings.insert_pass
#print axioms JsProof.Objects.ArraySort.Ratings.insert_front
#print axioms JsProof.Objects.ArraySort.Ratings.insert_buckets
#print axioms JsProof.Objects.ArraySort.Ratings.order_buckets
#print axioms JsProof.Objects.ArraySort.Ratings.stable_buckets
#print axioms JsProof.Objects.ArraySort.Ratings.unstamped
#print axioms JsProof.Objects.ArraySort.Ratings.stamped
#print axioms JsProof.Objects.ArraySort.Ratings.decorate_stamped
#print axioms JsProof.Objects.ArraySort.Ratings.stable_payload
#print axioms JsProof.Objects.ArraySort.Ratings.sorted_values
#print axioms JsProof.Objects.ArraySort.Ratings.ranked
#print axioms JsProof.Objects.ArraySort.Ratings.unique_permutation
#print axioms JsProof.Objects.ArraySort.Ratings.identity_preserved
#print axioms JsProof.Objects.ArraySort.Dense.dense_slot
#print axioms JsProof.Objects.ArraySort.Dense.initial
#print axioms JsProof.Objects.ArraySort.Dense.Framed.id
#print axioms JsProof.Objects.ArraySort.Dense.Framed.trans
#print axioms JsProof.Objects.ArraySort.Dense.update
#print axioms JsProof.Objects.ArraySort.Dense.store
#print axioms JsProof.Objects.ArraySort.Dense.store_all
#print axioms JsProof.Objects.ArraySort.Dense.prepared
#print axioms JsProof.Objects.ArraySort.Dense.visit
#print axioms JsProof.Objects.ArraySort.Dense.execute
#print axioms JsProof.Test262.ArrayRatings.Source.body
#print axioms JsProof.Test262.ArrayRatings.parse
#print axioms JsProof.Test262.ArrayRatings.verify
#print axioms JsProof.Test262.ArrayRatings.lexAll
#print axioms JsProof.Test262.ArrayRatings.candidate
#print axioms JsProof.Test262.ArrayRatings.digit_bounds
#print axioms JsProof.Test262.ArrayRatings.only_digits
#print axioms JsProof.Test262.ArrayRatings.emitted
#print axioms JsProof.Test262.ArrayRatings.count_rows
#print axioms JsProof.Test262.ArrayRatings.names
#print axioms JsProof.Test262.ArrayRatings.subtraction
#print axioms JsProof.Test262.ArrayRatings.group_append
#print axioms JsProof.Test262.ArrayRatings.emit_group
#print axioms JsProof.Test262.ArrayRatings.group_expand
#print axioms JsProof.Test262.ArrayRatings.expand_append
#print axioms JsProof.Test262.ArrayRatings.grouped
#print axioms JsProof.Test262.ArrayRatings.all_join
#print axioms JsProof.Test262.ArrayRatings.valid_group
#print axioms JsProof.Test262.ArrayRatings.valid_sorted
#print axioms JsProof.Test262.ArrayRatings.dense_sort
#print axioms JsProof.Test262.ArrayRatings.final_append
#print axioms JsProof.Test262.ArrayRatings.next_last
#print axioms JsProof.Test262.ArrayRatings.reduce_append
#print axioms JsProof.Test262.ArrayRatings.same_run
#print axioms JsProof.Test262.ArrayRatings.summarize
#print axioms JsProof.Test262.ArrayRatings.equivalent
#print axioms JsProof.Test262.ArrayRatings.folded
#print axioms JsProof.Test262.ArrayRatings.count_stamp
#print axioms JsProof.Test262.ArrayRatings.size_storage
#print axioms JsProof.Test262.ArrayRatings.prototype
#print axioms JsProof.Test262.ArrayRatings.present
#print axioms JsProof.Test262.ArrayRatings.retained
#print axioms JsProof.Test262.ArrayRatings.sort_lookup
#print axioms JsProof.Test262.ArrayRatings.fold_lookup
#print axioms JsProof.Test262.ArrayRatings.begin
#print axioms JsProof.Test262.ArrayRatings.called
#print axioms JsProof.Test262.ArrayRatings.tick
#print axioms JsProof.Test262.ArrayRatings.visits
#print axioms JsProof.Test262.ArrayRatings.performed
#print axioms JsProof.Test262.ArrayRatings.ratings
#print axioms JsProof.Test262.ArrayRatings.ran
#print axioms JsProof.Test262.ArrayRatings.passBoth

theorem summary : candidate "\n\nconst array = [\n  { name: 'C14', rating: 2 },\n  { name: 'A09', rating: 3 },\n  { name: 'A10', rating: 3 },\n  { name: 'C11', rating: 2 },\n  { name: 'B05', rating: 4 },\n];\nassert.sameValue(array.length,5);\narray.sort((a,b)=>b.rating-a.rating);\nconst reduced=array.reduce((acc,element)=>{const letter=element.name.slice(0,1);const previousLetter=acc.slice(-1);if(previousLetter===letter){return acc;}return acc+letter;},'');assert.sameValue(reduced,'BAC');" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayRatings.summary

theorem plain : candidate "\n\nconst array = [\n  { name: 'A', rating: 3 },\n  { name: 'B', rating: 4 },\n  { name: 'C', rating: 2 },\n];\nassert.sameValue(array.length,3);\narray.sort((a,b)=>b.rating-a.rating);\nconst reduced=array.reduce((acc,element)=>acc+element.name,'');assert.sameValue(reduced,'BAC');" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayRatings.plain

theorem bad_summary : candidate "\n\nconst array = [\n  { name: 'C14', rating: 2 },\n  { name: 'A09', rating: 3 },\n  { name: 'A10', rating: 3 },\n  { name: 'C11', rating: 2 },\n  { name: 'B05', rating: 4 },\n];\nassert.sameValue(array.length,5);\narray.sort((a,b)=>b.rating-a.rating);\nconst reduced=array.reduce((acc,element)=>{const letter=element.name.slice(0,1);const previousLetter=acc.slice(-1);if(previousLetter===letter){return acc;}return acc+letter;},'');assert.sameValue(reduced,'BAA');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayRatings.bad_summary

theorem bad_length : candidate "\n\nconst array = [\n  { name: 'A', rating: 3 },\n  { name: 'B', rating: 4 },\n  { name: 'C', rating: 2 },\n];\nassert.sameValue(array.length,4);\narray.sort((a,b)=>b.rating-a.rating);\nconst reduced=array.reduce((acc,element)=>acc+element.name,'');assert.sameValue(reduced,'BAC');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayRatings.bad_length

theorem wrong_order : candidate "\n\nconst array = [\n  { name: 'C14', rating: 2 },\n  { name: 'A09', rating: 3 },\n  { name: 'A10', rating: 3 },\n  { name: 'C11', rating: 2 },\n  { name: 'B05', rating: 4 },\n];\nassert.sameValue(array.length,5);\narray.sort((a,b)=>a.rating-b.rating);\nconst reduced=array.reduce((acc,element)=>{const letter=element.name.slice(0,1);const previousLetter=acc.slice(-1);if(previousLetter===letter){return acc;}return acc+letter;},'');assert.sameValue(reduced,'BAC');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayRatings.wrong_order

theorem wrong_slice : candidate "\n\nconst array = [\n  { name: 'C14', rating: 2 },\n  { name: 'A09', rating: 3 },\n  { name: 'A10', rating: 3 },\n  { name: 'C11', rating: 2 },\n  { name: 'B05', rating: 4 },\n];\nassert.sameValue(array.length,5);\narray.sort((a,b)=>b.rating-a.rating);\nconst reduced=array.reduce((acc,element)=>{const letter=element.name.slice(0,1);const previousLetter=acc.slice(1);if(previousLetter===letter){return acc;}return acc+letter;},'');assert.sameValue(reduced,'BAC');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayRatings.wrong_slice

theorem bad_spelling : candidate "\n\nconst array = [\n  { name: 'C'4', rating: 2 },\n  { name: 'A09', rating: 3 },\n  { name: 'A10', rating: 3 },\n  { name: 'C11', rating: 2 },\n  { name: 'B05', rating: 4 },\n];\nassert.sameValue(array.length,5);\narray.sort((a,b)=>b.rating-a.rating);\nconst reduced=array.reduce((acc,element)=>{const letter=element.name.slice(0,1);const previousLetter=acc.slice(-1);if(previousLetter===letter){return acc;}return acc+letter;},'');assert.sameValue(reduced,'BAC');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayRatings.bad_spelling

theorem bad_boundary : candidate "\n\nconst array = [\n  { name: 'C14', rating: 2 },\n  { name: 'A09', rating: 3 },\n  { name: 'A10', rating: 3 },\n  { name: 'C11', rating: 2 },\n  { name: 'B05', rating: 4 },\n];\nassert.sameValue(array.length,5);\narray.sort((a,b)=>b.rating-a.rating);\nconst reduced=array.reduce((acc,element)=>{const letter=element.name.slice(0,1);const previousLetter=acc.slice(-1);if(previousLetter===letter){return\nacc;}return acc+letter;},'');assert.sameValue(reduced,'BAC');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayRatings.bad_boundary
end JsProof.Test262.ArrayRatings
