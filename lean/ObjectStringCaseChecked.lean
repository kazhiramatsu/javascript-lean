import ObjectStringCaseData

/-! All four pinned tables are checked by kernel reduction. The
context property specification is membership in some interval,
independent of the order in which a lookup visits subtrees. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

namespace JsProof.Objects.Strings.Casing

inductive InRange : Ranges → Nat → Prop
  | here : i ≤ n → n ≤ j → InRange (.node i j l r) n
  | left : InRange l n → InRange (.node i j l r) n
  | right : InRange r n → InRange (.node i j l r) n

variable {t : Ranges} {a b n : Nat}

theorem InRange.locate (hit : InRange t n) (valid : ordered a b t = true) :
    a ≤ n ∧ n < b ∧ t.contains n = true := by
  induction hit generalizing a b with
  | here lo hi =>
    rw [ordered,Bool.and_eq_true,Bool.and_eq_true] at valid
    obtain ⟨ai,_,jb⟩ := of_decide_eq_true valid.1.1
    refine ⟨Nat.le_trans ai lo,Nat.lt_of_le_of_lt hi jb,?_⟩
    rw [JsProof.Test262.Unicode.Ranges.contains,ite_eq_right (Nat.not_lt_of_ge lo),
      ite_eq_right (Nat.not_lt_of_ge hi)]
  | left _ ih =>
    rw [ordered,Bool.and_eq_true,Bool.and_eq_true] at valid
    obtain ⟨_,ij,jb⟩ := of_decide_eq_true valid.1.1
    obtain ⟨lo,hi,known⟩ := ih valid.1.2
    refine ⟨lo,Nat.lt_trans hi (Nat.lt_of_le_of_lt ij jb),?_⟩
    rw [JsProof.Test262.Unicode.Ranges.contains,ite_eq_left hi,known]
  | right _ ih =>
    rw [ordered,Bool.and_eq_true,Bool.and_eq_true] at valid
    obtain ⟨ai,ij,_⟩ := of_decide_eq_true valid.1.1
    obtain ⟨lo,hi,known⟩ := ih valid.2
    have low := Nat.le_trans ij (Nat.le_of_lt lo)
    refine ⟨Nat.le_trans ai low,hi,?_⟩
    rw [JsProof.Test262.Unicode.Ranges.contains,ite_eq_right (Nat.not_lt_of_ge low),
      ite_eq_left (Nat.lt_of_succ_le lo),known]

theorem contains_sound (hit : t.contains n = true) : InRange t n := by
  induction t with
  | empty => cases hit
  | node i j _ _ left right =>
    rw [JsProof.Test262.Unicode.Ranges.contains] at hit
    split at hit
    next => exact .left (left hit)
    next ge =>
      split at hit
      next => exact .right (right hit)
      next le => exact .here (Nat.le_of_not_lt ge) (Nat.le_of_not_lt le)

theorem contains_iff (valid : ordered a b t = true) :
    t.contains n = true ↔ InRange t n :=
  ⟨contains_sound,fun hit => (hit.locate valid).2.2⟩

theorem unicode_checked : unicode.checked = true := by rfl

theorem checked :
    unicode.lower.valid 0 0x110000 = true ∧ unicode.upper.valid 0 0x110000 = true ∧
    ordered 0 0x110000 unicode.cased = true ∧ ordered 0 0x110000 unicode.ignorable = true := by
  have ok := unicode_checked
  rw [Data.checked,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

theorem lower_iff : unicode.lower.read n = xs ↔ Maps unicode.lower n xs := read_iff checked.1

theorem upper_iff : unicode.upper.read n = xs ↔ Maps unicode.upper n xs := read_iff checked.2.1

theorem cased_iff : unicode.cased.contains n = true ↔ InRange unicode.cased n :=
  contains_iff checked.2.2.1

theorem ignorable_iff : unicode.ignorable.contains n = true ↔ InRange unicode.ignorable n :=
  contains_iff checked.2.2.2

end JsProof.Objects.Strings.Casing
