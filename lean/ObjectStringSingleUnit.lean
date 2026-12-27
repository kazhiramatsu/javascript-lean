import ObjectStringPositionLaws

/-! ECMA-262 (2025) §22.1.3.2 Note 1. At integral Number positions
where both additions are exact, charAt(pos) agrees with the clipped
substring(pos,pos+1). This holds without assuming well-formed Unicode. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Strings.SingleUnit
open Values (Text Number Datum)

def read (s : Text) : Int → Text
  | .ofNat n => (Text.atUnit s n).getD []
  | .negSucc _ => []

variable {s : Text} {i : Int} {k : Nat}

theorem one (inside : k < s.length) : (s.drop k).take 1 = [s[k]] := by
  induction s generalizing k with
  | nil => cases inside
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (Nat.lt_of_succ_lt_succ inside)

theorem clip (s : Text) (k : Nat) :
    Segment.substring.answer s (.natural k) (some (.natural (k+1))) =
      (Text.atUnit s k).getD [] := by
  simp only [Segment.answer,Segment.window,Segment.bound,ArrayEdit.clamp,
    Option.map_some,Option.getD_some,Span.read,Span.count]
  cases Nat.lt_or_ge k s.length with
  | inl good =>
    rw [Nat.min_eq_right (Nat.le_of_lt good),Nat.min_eq_right (Nat.succ_le_of_lt good),
      Nat.min_eq_left (Nat.le_succ _),Nat.max_eq_right (Nat.le_succ _),
      Nat.succ_eq_add_one,Nat.add_sub_cancel_left,one good,Text.atUnit_get good]
    rfl
  | inr past =>
    rw [Nat.min_eq_left past,Nat.min_eq_left (Nat.le_succ_of_le past),Nat.min_self,
      Nat.max_self,Nat.sub_self,Text.atUnit_none.mpr past]
    rfl

theorem point (s : Text) (safe : i.natAbs ≤ 2^53) :
    Point.charAt.answer s (ArraySearch.truncate (.ofInt i)) = .text (read s i) := by
  cases i with
  | ofNat n =>
    rw [show Number.ofInt (.ofNat n) = .ofNat n from rfl,ArraySearch.trunc_nat (n:=n) safe]
    cases Nat.lt_or_ge n s.length with
    | inl good => rw [absolute good];rfl
    | inr past => rw [off_end _ past,read,Text.atUnit_none.mpr past];rfl
  | negSucc n => rw [ArraySearch.trunc_negative safe];rfl

theorem segment (s : Text) (safe : i.natAbs ≤ 2^53) (next : (i+1).natAbs ≤ 2^53) :
    Segment.substring.answer s (ArraySearch.truncate (.ofInt i))
      (some (ArraySearch.truncate (.ofInt (i+1)))) = read s i := by
  cases i with
  | ofNat n =>
    change Segment.substring.answer s (ArraySearch.truncate (.ofNat n))
      (some (ArraySearch.truncate (.ofNat (n+1)))) = _
    rw [ArraySearch.trunc_nat (n:=n) safe,ArraySearch.trunc_nat (n:=n+1) next]
    exact clip s n
  | negSucc n =>
    rw [ArraySearch.trunc_negative safe]
    cases n with
    | zero =>
      change Segment.substring.answer s (.negative 0)
        (some (ArraySearch.truncate (.ofNat 0))) = []
      rw [ArraySearch.trunc_nat (by decide)]
      simp only [Segment.answer,Segment.window,Segment.bound,ArrayEdit.clamp,
        Option.map_some,Option.getD_some,Nat.min_zero]
      rfl
    | succ n =>
      change Segment.substring.answer s (.negative (n+1))
        (some (ArraySearch.truncate (.ofInt (.negSucc n)))) = []
      rw [ArraySearch.trunc_negative next];rfl

theorem charAt_substring (s : Text) (safe : i.natAbs ≤ 2^53) (next : (i+1).natAbs ≤ 2^53) :
    Point.charAt.answer s (ArraySearch.truncate (.ofInt i)) =
      .text (Segment.substring.answer s (ArraySearch.truncate (.ofInt i))
        (some (ArraySearch.truncate (.ofInt (i+1))))) := by
  rw [point s safe,segment s safe next]

end JsProof.Objects.Strings.SingleUnit
