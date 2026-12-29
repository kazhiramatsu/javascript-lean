import Test262ArraySortDeleteAccess

/-!
Each callback requests an actual resize. Repeating an equal-length
resize preserves every live byte but does not eliminate the request.
The second element-width iteration takes the previous iteration's
post-failure buffer, with both earlier writes still present.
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
open ArraySort.Abort (Allowed)

def Change (e : Element) (a b : Block) := Resize 0 a (4*e.bytes) true (true,b)

variable {e : Element} {le : Bool} {a b c : Block} {qs : List Query}

theorem repeated (ok : Current e le after a) (legal : Allowed initial qs) :
    ∃ b, Effects (Change e) a qs b ∧ Current e le after b := by
  induction qs generalizing a with
  | nil => exact ⟨a,.done,ok⟩
  | cons q qs ih =>
    obtain ⟨moved,next⟩ := grow ok
    have still : Current e le after (resized 0 a (4*e.bytes)) := by
      refine ⟨next.maximum,next.bytes.bound,next.bytes.size,next.bytes.max,?_⟩
      intro i live
      have present := next.bytes.atIndex i live
      rw [Buffer.after] at present
      simpa only [ite_eq_left live] using present
    obtain ⟨last,rest,holds⟩ := ih still (fun _ m => legal _ (.tail _ m))
    exact ⟨last,.more moved (answer legal (.head _)) rest,holds⟩

theorem changes (start : Current e le before a) (legal : Schedule qs) :
    ∃ b, Effects (Change e) a qs b ∧ Current e le after b := by
  cases qs with
  | nil => exact False.elim (legal.2 rfl)
  | cons q qs =>
    obtain ⟨moved,ok⟩ := grow start
    obtain ⟨last,rest,holds⟩ := repeated (qs:=qs) ok (fun _ m => legal.1 _ (.tail _ m))
    exact ⟨last,.more moved (answer legal.1 (.head _)) rest,holds⟩

def finished (up : Bool) :=
  IteratorStable.setCell (IteratorStable.setCell after 0 (if up then 1 else 2))
    1 (if up then 2 else 1)

def output (up : Bool) : List Nat := if up then [1,2,0,0] else [2,1,0,0]

def results (up : Bool) := (output up).map (fun n => Datum.number (.ofNat n))

theorem stored (start : Current e le after a) (up : Bool) :
    ∃ b, Writes full e le 0 (order up) after (active e a) (finished up) (active e b) ∧
      Current e le (finished up) b := by
  have ok : writes full after 0 (order up) = some (finished up) := by cases up <;> rfl
  obtain ⟨b,done,img⟩ := TypedSortResize.put start.bytes ok
  refine ⟨actual b,?_,rfl,?_⟩
  · rw [restore img];exact done
  · rw [restore img];exact img

theorem live {up : Bool} (last : Current e le (finished up) b) :
    (full.record e b).length = some 4 := IteratorResize.measured last.bytes

theorem rejected {up : Bool} (last : Current e le (finished up) b)
    (h : TypedArrayOrdinary.Store) :
    TypedArrayDelete.Removal (snapshot e le b) h (indexKey 2) false h := by
  have key := TypedSearch.key_proof (i:=2) (by decide)
  exact .valid key.canonical (key.valid _ _ (live last) (by decide))


end View
end JsProof.Test262.ArraySortDelete
