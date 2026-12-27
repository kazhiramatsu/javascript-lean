import ObjectStringSearchLimits

/-! ECMA-262 (2025) §§22.1.3.7–9, 22.1.3.11 and 22.1.3.24. The
Script fragment explicitly requires the StringLastIndexOf precondition
for lastIndexOf. The internal Nat functions are mathematical totals. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings
open Values (Datum Text Number)
open Occurrence (At)

inductive Search where
  | endsWith | includes | indexOf | lastIndexOf | startsWith
  deriving Repr, Lean.ToExpr, DecidableEq

def Search.name : Search → String
  | .endsWith => "endsWith"
  | .includes => "includes"
  | .indexOf => "indexOf"
  | .lastIndexOf => "lastIndexOf"
  | .startsWith => "startsWith"

def Search.guarded : Search → Bool
  | .indexOf | .lastIndexOf => false
  | _ => true

def Search.clamp (s : Text) (n : Number) := ArrayEdit.clamp s.length (ArraySearch.truncate n)

def Search.lastStart (s q : Text) (n : Number) :=
  let limit := s.length - q.length
  if n.isNaN then limit else ArrayEdit.clamp limit (ArraySearch.truncate n)

def Search.index : Option Nat → Datum
  | none => .number (Number.ofInt (-1))
  | some i => .number (Number.ofNat i)

def Search.ending (s q : Text) (boundary : Nat) :=
  decide (q.length ≤ boundary) && Occurrence.test s q (boundary - q.length)

def Search.answer (s q : Text) (n : Number) : Search → Datum
  | .endsWith => .flag (ending s q (clamp s n))
  | .includes => .flag (Occurrence.first s q (clamp s n)).isSome
  | .indexOf => index (Occurrence.first s q (clamp s n))
  | .lastIndexOf => index (Occurrence.last s q (lastStart s q n))
  | .startsWith => .flag (Occurrence.test s q (clamp s n))

variable {s q : Text} {i j : Nat}

theorem Search.clamp_le (s : Text) (n : Number) : clamp s n ≤ s.length := ArrayEdit.clamp_le ..

theorem Search.lastStart_valid (le : q.length ≤ s.length) (n : Number) :
    lastStart s q n + q.length ≤ s.length := by
  have hi : lastStart s q n ≤ s.length - q.length := by
    rw [lastStart]
    split
    · exact Nat.le_refl _
    · exact ArrayEdit.clamp_le ..
  exact Nat.le_trans (Nat.add_le_add_right hi _) (Nat.le_of_eq (Nat.sub_add_cancel le))

theorem Search.last_nan (s q : Text) : lastStart s q .nan = s.length - q.length := rfl

theorem Search.nan (s : Text) : clamp s .nan = 0 := by
  rw [clamp,ArraySearch.trunc_special.1,ArrayEdit.clamp,Nat.min_eq_right (Nat.zero_le _)]

theorem Search.matches_end :
    ending s q j = true ↔ ∃ i, i + q.length = j ∧ At s q i := by
  rw [ending,Bool.and_eq_true,decide_eq_true_eq,Occurrence.test_iff]
  constructor
  · exact fun hit => ⟨_,Nat.sub_add_cancel hit.1,hit.2⟩
  · rintro ⟨i,rfl,found⟩
    rw [Nat.add_sub_cancel]
    exact ⟨Nat.le_add_left ..,found⟩

theorem Search.ends_before (short : j < q.length) (s : Text) : ending s q j = false := by
  rw [ending,decide_eq_false (Nat.not_le_of_lt short)]
  rfl

theorem Search.matches_start :
    Occurrence.test s q j = true ↔ At s q j := Occurrence.test_iff

theorem Search.matches_any (n : Number) :
    (Occurrence.first s q (clamp s n)).isSome = true ↔ ∃ j, clamp s n ≤ j ∧ At s q j :=
  Occurrence.first_any (clamp_le _ _)

theorem Search.matches_first (n : Number) :
    Occurrence.first s q (clamp s n) = some i ↔
      clamp s n ≤ i ∧ At s q i ∧ ∀ j, clamp s n ≤ j → j < i → ¬At s q j :=
  Occurrence.first_iff (clamp_le _ _)

theorem Search.matches_last (n : Number) :
    Occurrence.last s q (lastStart s q n) = some i ↔
      i ≤ lastStart s q n ∧ At s q i ∧ ∀ j, i < j → j ≤ lastStart s q n → ¬At s q j :=
  Occurrence.last_iff

theorem Search.empty_answers (s : Text) (n : Number) :
    answer s [] n .endsWith = .flag true ∧ answer s [] n .startsWith = .flag true ∧
    answer s [] n .includes = .flag true ∧
    answer s [] n .indexOf = .number (Number.ofNat (clamp s n)) ∧
    answer s [] n .lastIndexOf = .number (Number.ofNat (lastStart s [] n)) := by
  have le := clamp_le s n
  have bound : lastStart s [] n ≤ s.length := lastStart_valid (q:=[]) (s:=s) (Nat.zero_le _) n
  have found := @Occurrence.empty s (clamp s n) |>.mpr le
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact congrArg Datum.flag (matches_end.mpr ⟨_,rfl,found⟩)
  · exact congrArg Datum.flag (Occurrence.test_iff.mpr found)
  · rw [answer,Occurrence.first_empty le];rfl
  · rw [answer,Occurrence.first_empty le];rfl
  · rw [answer,Occurrence.last_empty bound];rfl

end JsProof.Objects.Strings
