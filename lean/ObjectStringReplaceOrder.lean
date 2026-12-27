import ObjectStringReplacePositions

/-! The match list is uniquely determined by leftmost, non-overlapping
searches in the original text. An empty pattern matches once at each
gap, including the gap after the last UTF-16 code unit. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Replacement
open Values (Text)
open Occurrence (At)

variable {s q : Text} {start i j : Nat} {m : Mode} {is js : List Nat}

theorem First.unique (a : First s q start i) (b : First s q start j) : i = j :=
  Option.some.inj ((first_iff.mpr a).symm.trans (first_iff.mpr b))

theorem Matches.unique (a : Matches s q m start is) (b : Matches s q m start js) :
    is = js := by
  induction a generalizing js with
  | done no =>
    cases b with
    | done => rfl
    | one hit | more hit _ => exact False.elim (no _ hit.1 hit.2.1)
  | one hit =>
    cases b with
    | done no => exact False.elim (no _ hit.1 hit.2.1)
    | one other => rw [hit.unique other]
  | more hit _ ih =>
    cases b with
    | done no => exact False.elim (no _ hit.1 hit.2.1)
    | more other tail =>
      cases hit.unique other
      rw [ih tail]

theorem positions_iff : positions m s q = is ↔ Matches s q m 0 is :=
  ⟨fun eq => eq ▸ correct m s q,fun proof => (correct m s q).unique proof⟩

theorem Matches.member (ok : Matches s q m start is) (present : j ∈ is) :
    start ≤ j ∧ At s q j := by
  induction ok with
  | done => cases present
  | one hit =>
    cases present with
    | head => exact ⟨hit.1,hit.2.1⟩
    | tail _ impossible => cases impossible
  | more hit _ ih =>
    cases present with
    | head => exact ⟨hit.1,hit.2.1⟩
    | tail _ later =>
      obtain ⟨lo,found⟩ := ih later
      exact ⟨Nat.le_trans hit.1 (Nat.le_trans (Nat.le_of_lt (progress ..).1) lo),found⟩

theorem Matches.separated (ok : Matches s q m start (i :: is)) (later : j ∈ is) :
    i < j ∧ i + q.length ≤ j := by
  cases ok with
  | one => cases later
  | more _ tail =>
    have lo := (tail.member later).1
    exact ⟨Nat.lt_of_lt_of_le (progress ..).1 lo,Nat.le_trans (progress ..).2 lo⟩

theorem Matches.gaps (proof : Matches s [] .all start is) :
    is.length = s.length + 1 - start := by
  induction is generalizing start with
  | nil =>
    cases proof with
    | done no =>
      have beyond : s.length < start := Nat.lt_of_not_ge fun le =>
        no start (Nat.le_refl _) (Occurrence.empty.mpr le)
      exact (Nat.sub_eq_zero_of_le beyond).symm
  | cons i rest ih =>
    cases proof with
    | more first tail =>
      have le := Nat.le_trans first.1 (Occurrence.bounded first.2.1)
      have same := first.unique (first_iff.mp (Occurrence.first_empty le))
      cases same
      have recur := ih tail
      change rest.length = s.length + 1 - (i + 1) at recur
      rw [List.length_cons,recur,Nat.add_sub_add_right,
        Nat.add_comm s.length 1,Nat.add_sub_assoc le,Nat.add_comm]

theorem empty_count (s : Text) : (positions .all s []).length = s.length + 1 :=
  (correct .all s []).gaps

end JsProof.Objects.Strings.Replacement
