import Test262ArraySortDeleteResize

/-!
Two stores commit to the expanded buffer. Then index two is valid
on the latest witness. Integer-indexed [[Delete]] returns false,
so DeletePropertyOrThrow raises TypeError before visiting index
three. The own length getter is still consulted for compareArray.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed SetRead)
open TypedArrayResize (format)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open IteratorResize (Buffer Image owner extent span)
open IteratorResizeEdit (unpackCells memory)
open TypedSortResize (full writes Writes numbers)
open IteratorResizeCallback (cells)
open ForOf.Resize (scalar conversion load)
open Assign (indexKey lengthKey)
open ArraySortPair (data)
open TypedArrays.Order (Query)
namespace View
set_option exponentiation.threshold 4096
def Supported (e : Element) := e = .uint8 ∨ e = .uint32

structure Prefix (up : Bool) : Prop where
  assignments : ArrayRange.Steps range (realm after) (ArraySort.puts owner 0 (values up))
    (.normal (),realm (finished up))
  first : remove (realm (finished up)) owner (indexKey 2) =
    some (.typeError,realm (finished up))
  stop : ArrayRange.Steps range (realm after) (ArraySort.script plan (values up))
    (.typeError,realm (finished up))

theorem committed (up : Bool) : Prefix up := by
  have done : ArrayRange.Steps range (realm after) (ArraySort.puts owner 0 (values up))
      (.normal (),realm (finished up)) := by
    apply ArrayRange.perform_iff.mp
    cases up <;> kernel_rfl
  have blocked : remove (realm (finished up)) owner (indexKey 2) =
      some (.typeError,realm (finished up)) := by cases up <;> rfl
  have tail : ArrayRange.Steps range (realm (finished up)) (ArraySort.deletions owner 2 2)
      (.typeError,realm (finished up)) := .typeError blocked
  refine ⟨done,blocked,?_⟩
  cases up <;> exact done.append tail

structure Visible (e : Element) (le up : Bool) (z : Block) : Prop where
  size : (full.record e z).length = some 4
  own : Get actor (realm (finished up)) owner lengthKey (.object owner)
    (realm (finished up)).nodes.length (.normal (data 4),realm (finished up))
  elements : TypedSortResize.Reads full (finished up) e le (active e z) 0 (output up)
  values : (output up).map (scalar e) = results up

variable {e : Element} {le up : Bool} {a b z : Block} {qs : List Query}

theorem visible (kind : Supported e) (ok : Current e le (finished up) z) :
    Visible e le up z := by
  have seen := TypedSortResize.read (r:=full) ok.bytes (i:=0) (n:=4)
    (by cases up <;> decide)
  refine ⟨live ok,(overridden _).read,?_,?_⟩
  · cases up <;> exact seen
  · rcases kind with rfl|rfl <;> cases up <;> rfl

structure Sorted (e : Element) (le : Bool) (b : Block) (qs : List Query)
    (up : Bool) (z : Block) : Prop where
  getter : Overridden before
  setup : ArraySort.prepare ops (realm before) request = some (.normal plan,realm before)
  collected : ArraySort.Visits ops plan (realm before) 0 [] (.normal initial,realm before) 4
  slots : Entries e le b
  queries : Schedule qs
  effect : ∃ grown, Effects (Change e) b qs grown ∧ Current e le after grown ∧
    Writes full e le 0 (order up) after (active e grown) (finished up) (active e z)
  result : Current e le (finished up) z
  erase : ∀ h, TypedArrayDelete.Removal (snapshot e le z) h (indexKey 2) false h
  abrupt : Prefix up
  observed : Visible e le up z

theorem sorted (kind : Supported e) (start : Current e le before b) (legal : Schedule qs)
    (up : Bool) : ∃ z, Sorted e le b qs up z := by
  obtain ⟨grown,effects,ready⟩ := changes start legal
  obtain ⟨z,commits,done⟩ := stored ready up
  exact ⟨z,overridden _,capture.1,capture.2,entries start,legal,
    ⟨grown,effects,ready,commits⟩,done,rejected done,committed up,visible kind done⟩

theorem all_permutations (kind : Supported e) (start : Current e le before b)
    (legal : Schedule qs) {xs : List V} (any : xs.Perm initial) :
    ∃ up z, xs = values up ∧ Sorted e le b qs up z ∧
      ArrayRange.Steps range (realm after) (ArraySort.script plan xs)
        (.typeError,realm (finished up)) := by
  obtain ⟨up,rfl⟩ := exhaustive any
  obtain ⟨z,observed⟩ := sorted kind start legal up
  exact ⟨up,z,rfl,observed,observed.abrupt.stop⟩


end View
end JsProof.Test262.ArraySortDelete
