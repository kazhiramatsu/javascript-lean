import ObjectStringSplit

/-! Stream a non-empty UTF-16 separator through a candidate suffix.
This avoids dropping the already consumed input from the beginning
at every candidate position. The proof recovers the ordinary Split
relation, including the final empty field and the field limit. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Strings.Splitting.Stream
open Values (Text)
open Replacement (Matches)
open Occurrence (At)

def scan (n : Nat) (q : Text) : Nat → Nat → Text → List Nat
  | 0,_,_ | _+1,_,[] => []
  | fuel+1,i,x::xs =>
    if decide (i+q.length ≤ n) && decide ((x::xs).take q.length = q) then
      i::scan n q fuel (i+q.length) ((x::xs).drop q.length)
    else scan n q fuel (i+1) xs

variable {s q : Text} {i n : Nat} {hits : List Nat}

theorem skip (miss : ¬At s q i) (more : Matches s q .all (i+1) hits) :
    Matches s q .all i hits := by
  cases more with
  | done no =>
    refine .done fun j ge atJ => ?_
    cases Nat.eq_or_lt_of_le ge with
    | inl eq => exact miss (eq.symm ▸ atJ)
    | inr later => exact no j later atJ
  | more first tail =>
    refine .more ⟨Nat.le_trans (Nat.le_succ i) first.1,first.2.1,?_⟩ tail
    intro j ge lt atJ
    cases Nat.eq_or_lt_of_le ge with
    | inl eq => exact miss (eq.symm ▸ atJ)
    | inr later => exact first.2.2 j later lt atJ

theorem scanned (nonempty : q ≠ []) (rest : Text) (seen : s.drop i = rest)
    (enough : rest.length < n) : Matches s q .all i (scan s.length q n i rest) := by
  induction n generalizing i rest with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ fuel ih =>
    cases rest with
    | nil =>
      rw [scan]
      refine .done fun j later hit => ?_
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le later
      have empty : s.drop (i+d) = [] := by rw [← List.drop_drop,seen,List.drop_nil]
      have equal := hit.2
      rw [empty,List.take_nil] at equal
      exact nonempty equal.symm
    | cons x xs =>
      have smaller : xs.length < fuel := Nat.lt_of_succ_lt_succ enough
      rw [scan]
      by_cases yes : i+q.length ≤ s.length ∧ (s.drop i).take q.length = q
      · have test : (decide (i+q.length ≤ s.length) &&
            decide ((x::xs).take q.length = q)) = true := by
          rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,← seen]
          exact yes
        rw [ite_eq_left test]
        refine .more ⟨Nat.le_refl i,yes,fun _ ge lt => False.elim (Nat.not_lt_of_ge ge lt)⟩ ?_
        rw [advance nonempty]
        apply ih
        · rw [← List.drop_drop,seen]
        · cases q with
          | nil => exact False.elim (nonempty rfl)
          | cons =>
            rw [List.length_cons,List.drop_succ_cons,List.length_drop]
            exact Nat.lt_of_le_of_lt (Nat.sub_le ..) smaller
      · have no : ¬(decide (i+q.length ≤ s.length) &&
            decide ((x::xs).take q.length = q)) = true := by
          rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,← seen]
          exact yes
        rw [ite_eq_right no]
        apply skip yes
        apply ih _ _ smaller
        rw [← List.drop_drop,seen,List.drop_succ_cons,List.drop_zero]

def positions (s q : Text) := scan s.length q (s.length+1) 0 s

theorem matched (s q : Text) (nonempty : q ≠ []) :
    Matches s q .all 0 (positions s q) :=
  scanned nonempty s (List.drop_zero) (Nat.lt_succ_self _)

theorem fieldLength (s q : Text) (i : Nat) (hits : List Nat) :
    (fields s q i hits).length = hits.length + 1 := by
  induction hits generalizing i with
  | nil => rfl
  | cons j tail ih => rw [fields,List.length_cons,ih,List.length_cons]

def length (s q : Text) (limit : Nat) := min limit ((positions s q).length + 1)

theorem length_eq (s q : Text) (nonempty : q ≠ []) (limit : Nat) :
    (split s (some q) limit).length = length s q limit := by
  have out : Split s (some q) limit ((fields s q 0 (positions s q)).take limit) :=
    .fields nonempty (cuts (matched s q nonempty) nonempty limit)
  rw [split_iff.mpr out,List.length_take,fieldLength]
  rfl

end JsProof.Objects.Strings.Splitting.Stream
