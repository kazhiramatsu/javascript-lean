import ObjectKeyedCursor

/-!
A complete traversal without intervening writes returns exactly the
current live entries in order. Deletion and append examples relate a
suspended index to the table observed at the next resume.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

inductive Visits (xs : Table) : Cursor → List Entry → Prop
  | stop : Advanced xs c .done → Visits xs c []
  | more : Advanced xs c (.yield e j) → Visits xs (.openAt j) es → Visits xs c (e::es)

def remaining (xs : Table) : Cursor → List Entry
  | .closed => []
  | .openAt i => elements (xs.drop i)

variable {xs ys : Table} {c : Cursor} {es : List Entry} {j : Nat} {e : Entry}

theorem Advanced.empty (ok : Advanced xs c .done) : remaining xs c = [] := by
  cases ok with
  | closed => rfl
  | endOf no => exact no

theorem Advanced.cons (ok : Advanced xs c (.yield e j)) :
    remaining xs c = e::remaining xs (.openAt j) := by
  cases c with
  | closed => cases ok
  | openAt _ => exact ok.progress.2.2

theorem visits_iff : Visits xs c es ↔ remaining xs c = es := by
  constructor
  · intro ok
    induction ok with
    | stop last => exact last.empty
    | more step _ ih => exact step.cons.trans (congrArg (List.cons _) ih)
  · intro eq
    induction es generalizing c with
    | nil =>
      cases c with
      | closed => exact .stop .closed
      | openAt _ => exact .stop (.endOf eq)
    | cons e es ih =>
      cases step : advance xs c with
      | done =>
        have finish := (advance_iff.mp step).empty
        rw [finish] at eq
        cases eq
      | yield x i =>
        have hit := advance_iff.mp step
        rw [hit.cons] at eq
        obtain ⟨same,rest⟩ := List.cons.inj eq
        cases same
        exact .more hit (ih rest)

theorem visits_all (xs : Table) : Visits xs (.openAt 0) (elements xs) :=
  visits_iff.mpr rfl

theorem visits_count (ok : Visits xs (.openAt 0) es) : es.length = size xs := by
  rw [← visits_iff.mp ok,size_elements];rfl

theorem clear_ends (xs : Table) (c : Cursor) : Advanced (clear xs) c .done := by
  cases c with
  | closed => exact .closed
  | openAt i =>
    apply Advanced.endOf
    induction xs generalizing i with
    | nil => cases i <;> rfl
    | cons x xs ih =>
      cases i with
      | zero => exact ih 0
      | succ i => exact ih i

theorem delete_next (xs : Table) (e f : Entry) :
    Advanced (erase e.key (some e::some f::xs)) (.openAt 0) (.yield f 2) := by
  rw [erase,ite_eq_left rfl]
  apply Advanced.live (n := 1)
  exact .skip .head

theorem appended_after_pause (hit : Advanced xs c (.yield e xs.length))
    (fresh : lookup k xs = none) (v : Value) :
    Advanced (write k v xs) (advance xs c).cursor (.yield ⟨k,v⟩ (xs.length+1)) := by
  rw [advance_iff.mpr hit,append_fresh fresh]
  exact next_after_append _ _

end JsProof.Objects.Keyed
