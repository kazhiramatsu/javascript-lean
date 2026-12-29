import ObjectIteratorZipDenseBounds
import ObjectIteratorZipShape

/-!
A dense row retains precisely the records of the returning columns.
The lane projection uses the same Columns relation as Zip.Scanned.
A column exhausted on the last request stays retired on future requests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

namespace Dense

def lane (record : Nat → Record) (mode : Mode) (i : Nat) (c : Column) : Lane :=
  if mode = .longest ∧ retired i c = true then ⟨none,c.padding⟩
  else ⟨some (record c.index),c.padding⟩

def lanes (record : Nat → Record) (mode : Mode) (i : Nat) :=
  List.map (lane record mode i)

theorem item_lane (record : Nat → Record) (mode : Mode) {i c} (has : present i c = true) :
    lane record mode i c = ⟨some (record c.index),c.padding⟩ ∧
    lane record mode (i+1) c = ⟨some (record c.index),c.padding⟩ := by
  have early := present_iff.mp has
  have a : ¬ c.items.length < i := Nat.not_lt_of_ge (Nat.le_of_lt early)
  have b : ¬ c.items.length < i+1 := Nat.not_lt_of_ge early
  simp only [lane,retired,decide_eq_false a,decide_eq_false b,Bool.false_eq_true,and_false,
    ↓reduceIte,true_and]

theorem pad_lane (record : Nat → Record) {i c} (gone : present i c = false) :
    lane record .longest (i+1) c = ⟨none,c.padding⟩ ∧ read i c = c.padding := by
  have notEarly : ¬ i < c.items.length := fun h =>
    Bool.false_ne_true (gone.symm.trans (present_iff.mpr h))
  have b : c.items.length < i+1 := Nat.lt_succ_of_le (Nat.le_of_not_lt notEarly)
  constructor
  · rw [lane,ite_eq_left ⟨rfl,decide_eq_true b⟩]
  · rw [present] at gone
    rw [read]
    cases hit : atColumn c.items i <;> rw [hit] at gone
    · rfl
    · cases gone

theorem aligned (record : Nat → Record) {mode i} {xs : List Column}
    (early : mode = .longest ∨ xs.all (present i) = true) :
    Columns mode (lanes record mode i xs) (lanes record mode (i+1) xs) (xs.map (read i)) := by
  induction xs with
  | nil => exact .nil
  | cons c cs ih =>
    have tail : mode = .longest ∨ cs.all (present i) = true := by
      rcases early with e|e
      · exact .inl e
      · rw [List.all_cons,Bool.and_eq_true] at e
        exact .inr e.2
    change Columns mode (lane record mode i c :: lanes record mode i cs)
      (lane record mode (i+1) c :: lanes record mode (i+1) cs)
      (read i c :: cs.map (read i))
    cases here : present i c with
    | true =>
      obtain ⟨a,b⟩ := item_lane record mode here
      rw [a,b]
      exact .item (ih tail)
    | false =>
      have m : mode = .longest := by
        rcases early with e|e
        · exact e
        · rw [List.all_cons,Bool.and_eq_true] at e
          cases here.symm.trans e.1
      cases m
      obtain ⟨a,b⟩ := pad_lane record here
      rw [a,b]
      have remembered : (lane record .longest i c).padding = c.padding := by
        rw [lane];split <;> rfl
      have prior : lane record .longest i c =
          ⟨(lane record .longest i c).record,c.padding⟩ := by
        rw [← remembered]
      rw [prior]
      exact .pad (ih tail)

theorem row (record : Nat → Record) {mode i xs vs}
    (run : (step mode i xs).verdict = .row vs) :
    Columns mode (lanes record mode i xs) (lanes record mode (i+1) xs) vs := by
  rw [step,scan_outcome,outcome] at run
  split at run
  · split at run
    next ready =>
      cases run
      exact aligned record ready
    · split at run <;> cases run
  · cases run

end Dense

end JsProof.Objects.Iteration.Zip
