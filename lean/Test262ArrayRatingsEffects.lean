import Test262ArrayRatingsFold

/-!
All reduce calls run on the heap left by sort. The exact event list
contains the original object identity and prefix accumulator for each
sorted position. Comparator reads of the two ratings are pure.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRatings
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArraySort.Ratings (Grade group buckets ranked stable_payload sortedRows entry stamp lookup
  address gradeOf identity_preserved unique_permutation)

open ArrayCallback.Dense (buffer)
open ArraySort.Dense (Shape Framed Filled)
open Assign (lengthKey indexKey)

open ArrayCallback (Ops Request Progress Event Loop Invocation Visits Executes indexValue)
open ArrayCallback.Dense (base data)

abbrev Occurrence := Nat × Row

def events (f : Nat) (compact : Bool) (s : Text) (k : Nat) : List Occurrence → List Event
  | [] => []
  | p::ps => event f k s (address p) :: events f compact (step compact s p.2) (k+1) ps

variable {h : Memory} {rows : List Row} {k : Nat} {ys : List Occurrence}

theorem visits (call : Calls Unit) (f : Nat) (compact : Bool) (s : Text)
    (items : Members h rows) (all : ∀ p ∈ ys, ArraySort.Ratings.lookup rows p.1 = some p.2)
    (length : k + ys.length = rows.length)
    (full : Filled h 0 k (ys.map address)) :
    Visits (loop call f rows.length compact) h (progress s) k
      ⟨.normal (value (reduce compact s (ys.map Prod.snd))),h,events f compact s k ys⟩ := by
  induction ys generalizing k s with
  | nil => exact .done (Nat.not_lt.mpr (Nat.le_of_eq length.symm))
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at length
    have inside : k < rows.length := length ▸ Nat.le_add_right _ _
    have head : ArraySort.Dense.field h 0 k = some (.fresh (address p)) :=
      full 0 (address p) rfl
    have rest : Filled h 0 (k+1) (ps.map address) := by
      intro j x slot
      rw [Nat.succ_add,← Nat.add_succ]
      exact full (j+1) x slot
    have tail := ih (step compact s p.2) (fun x m => all x (.tail _ m)) length rest
    exact .more inside (tick call f k rows.length compact s items (all p (.head _)) head)
      rfl tail

theorem performed (call : Calls Unit) (f : Nat) (compact : Bool)
    (ready : Shape h 0 rows.length) (items : Members h rows)
    (all : ∀ p ∈ ys, ArraySort.Ratings.lookup rows p.1 = some p.2)
    (length : ys.length = rows.length) (full : Filled h 0 0 (ys.map address)) :
    Executes (foldOps call f compact) h (foldRequest f)
      ⟨.normal (value (reduce compact [] (ys.map Prod.snd))),h,events f compact [] 0 ys⟩ :=
  .ready (begin call f _ compact ready)
    (visits call f compact [] items all ((Nat.zero_add _).trans length) full)

theorem ratings (call : Calls Unit) (items : Members h rows)
    {i j : Nat} {a b : Row} (x : ArraySort.Ratings.lookup rows i = some a)
    (y : ArraySort.Ratings.lookup rows j = some b) :
    Get call h (j+1) rating (.object (j+1)) 1 (.normal (num b.grade.rating),h) ∧
    Get call h (i+1) rating (.object (i+1)) 1 (.normal (num a.grade.rating),h) ∧
    Compound.ArithmeticNumber.sum (.ofNat b.grade.rating) (Number.ofNat a.grade.rating).negate =
      some (.ofInt (Int.ofNat b.grade.rating - Int.ofNat a.grade.rating)) ∧
    ArraySort.le a.grade.key b.grade.key =
      decide ((Int.ofNat b.grade.rating - Int.ofNat a.grade.rating) ≤ 0) := by
  have get (k : Nat) (r : Row) (hit : ArraySort.Ratings.lookup rows k = some r) :
      Get call h (k+1) rating (.object (k+1)) 1 (.normal (num r.grade.rating),h) := by
    have own : (rowObject (root rows) r).own rating = some (.fresh (num r.grade.rating)) := rfl
    exact ⟨_,.own (items k r hit) own,.data⟩
  exact ⟨get j b y,get i a x,subtraction _ _⟩
end JsProof.Test262.ArrayRatings
