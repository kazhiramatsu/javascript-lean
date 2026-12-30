import ObjectIntlSegmentRecord

/-!
FindBoundary on first and last code units. No exact internal boundary
or word-like result is assumed. A partition containing a single span
has the converse property at every index.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SegmentWalk
open Values (Text)

def Single (g : Granularity) (s : Text) (ps : List Piece) :=
  ∀ i, i < s.length → ∃ e, containing g s i 0 ps = some e ∧
    e.index = 0 ∧ e.segment = s ∧ e.input = s ∧ Recorded e

def Split (g : Granularity) (s : Text) (ps : List Piece) :=
  ∃ first last, containing g s 0 0 ps = some first ∧
    containing g s (s.length-1) 0 ps = some last ∧
    first.index = 0 ∧ first.input = s ∧ first.segment ≠ s ∧
    0 < last.index ∧ last.index < s.length ∧ last.input = s ∧ last.segment ≠ s ∧
    Recorded first ∧ Recorded last

theorem single (g s ps) (one : ps.length = 1) (eq : s = flatten ps) : Single g s ps := by
  rcases ps with _|⟨p,_|⟨_,_⟩⟩
  · cases one
  · have same : s = p.text := by rw [eq,flatten,flatten,List.append_nil]
    intro i hi
    have lt : i < 0 + p.text.length := by rw [Nat.zero_add,← same]; exact hi
    rw [containing,ite_eq_right (Nat.not_lt_zero _),ite_eq_left lt]
    exact ⟨_,rfl,rfl,same.symm,rfl,recorded _⟩
  · cases one

theorem index_bound {g s ps i e} (mem : e ∈ run g s i ps) : i ≤ e.index := by
  induction ps generalizing i with
  | nil => cases mem
  | cons p ps ih =>
    rw [run] at mem
    cases mem with
    | head => exact Nat.le_refl _
    | tail _ h => exact Nat.le_trans (Nat.le_add_right _ _) (ih h)

theorem first_found (g : Granularity) (s : Text) (p : Piece) (ps) :
    containing g s 0 0 (p::ps) = some (make g s 0 p) := by
  have pos : 0 < 0 + p.text.length :=
    Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
  rw [containing,ite_eq_right (Nat.not_lt_zero _),ite_eq_left pos]

theorem apart (g : Granularity) (s : Text) (p q : Piece) (ps)
    (eq : s = flatten (p::q::ps)) : Split g s (p::q::ps) := by
  have short : p.text.length < s.length := by
    rw [eq,flatten,List.length_append]
    exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
  have ge : p.text.length ≤ s.length-1 := Nat.le_sub_one_of_lt short
  have lt : s.length-1 < s.length :=
    Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) short) (Nat.zero_lt_succ _)
  have limit : s.length = p.text.length + (flatten (q::ps)).length := by
    rw [eq,flatten,List.length_append]
  obtain ⟨e,located,mem,_⟩ := found g s (s.length-1) p.text.length (q::ps) ge
    (by rw [← limit]; exact lt)
  have proper := described g s (q::ps) p.text eq mem
  have positive : 0 < e.index := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (index_bound mem)
  have right : containing g s (s.length-1) 0 (p::q::ps) = some e := by
    rw [containing,ite_eq_right (Nat.not_lt_zero _),Nat.zero_add,ite_eq_right (Nat.not_lt_of_ge ge)]
    exact located
  have diff : e.segment ≠ s := by
    intro h
    have too := proper.2.2.2.1
    rw [h,Nat.add_comm] at too
    exact Nat.not_lt_of_ge too (Nat.lt_add_of_pos_right positive)
  refine ⟨_,_,first_found ..,right,rfl,rfl,?_,positive,proper.2.2.1,proper.1,diff,
    recorded _,recorded _⟩
  intro h
  change p.text = s at h
  rw [h] at short
  exact Nat.lt_irrefl _ short

theorem splitAtEnds (g : Granularity) (s : Text) (ps : List Piece)
    (many : 2 ≤ ps.length) (eq : s = flatten ps) : Split g s ps := by
  rcases ps with _|⟨p,_|⟨q,ps⟩⟩
  · exact (Nat.not_le_of_gt (by decide : 0 < 2) many).elim
  · exact (Nat.not_le_of_gt (by decide : 1 < 2) many).elim
  · exact apart _ _ _ _ _ eq

end JsProof.Objects.Intl.SegmentWalk
