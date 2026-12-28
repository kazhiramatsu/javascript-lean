import ObjectRegExpCanonical

/-! ECMA-262 (2025) §§22.2.2.7.1 and 22.2.2.9–9.6.
The Lu part of the alphabet is A–Z and the Kelvin sign. In u mode
the complement is formed before canonical comparison. In v mode
case folding is applied to sets before the complement is taken.
The witness for a matching element always belongs to the alphabet. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpFold

abbrev Upper (c : Nat) := Capital c ∨ c = 0x212A

def Image (p : Nat → Prop) (c : Nat) :=
  ∃ d, Allowed d ∧ p d ∧ simple d = simple c

theorem lower_is_fixed (h : Lower c) : simple c = c := by
  have no : ¬ Capital c := fun bad => Nat.not_lt_of_ge bad.2
    (Nat.lt_of_lt_of_le (by decide : 90 < 97) h.1)
  have small := h.2
  rw [simple,ite_eq_right no,ite_eq_right (Nat.ne_of_lt
    (Nat.lt_of_le_of_lt small (by decide : 122 < 0x017F))),
    ite_eq_right (Nat.ne_of_lt (Nat.lt_of_le_of_lt small (by decide : 122 < 0x212A)))]

theorem fold_fixed (c : Nat) : simple (simple c) = simple c := by
  conv => lhs;arg 1;rw [simple]
  split
  next cap =>
    conv => rhs;rw [simple,ite_eq_left cap]
    exact lower_is_fixed ⟨Nat.add_le_add_right cap.1 32,Nat.add_le_add_right cap.2 32⟩
  next =>
    split
    next eq => subst c;rfl
    next =>
      split
      next eq => subst c;rfl
      next => rfl

theorem upper_image : Image Upper c ↔ Lower (simple c) := by
  constructor
  · rintro ⟨d,_,upper,eq⟩
    rw [← eq]
    rcases upper with cap | h
    · rw [simple,ite_eq_left cap]
      exact ⟨Nat.add_le_add_right cap.1 32,Nat.add_le_add_right cap.2 32⟩
    · subst d;decide
  · intro lower
    have cap : Capital (simple c - 32) :=
      ⟨Nat.sub_le_sub_right lower.1 32,Nat.sub_le_sub_right lower.2 32⟩
    refine ⟨_,Or.inl (Nat.lt_of_le_of_lt cap.2 (by decide)),Or.inl cap,?_⟩
    rw [simple,ite_eq_left cap]
    exact Nat.sub_add_cancel (Nat.le_trans (by decide : 32 ≤ 97) lower.1)

theorem negative_image (ok : Allowed c) : Image (fun d => ¬ Upper d) c := by
  have bound := folded_ascii ok
  refine ⟨simple c,Or.inl bound,?_,fold_fixed c⟩
  intro upper
  rcases upper with cap | eq
  · have same := fold_fixed c
    rw [simple,ite_eq_left cap] at same
    exact Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 32)) same
  · rw [eq] at bound;exact (by decide : ¬0x212A < 128) bound

def upperClass (a : Alphabet) (fold positive : Bool) (c : Nat) : Bool :=
  if fold then
    if positive then decide (Lower (simple c))
    else if a = .sets then !decide (Lower (simple c)) else true
  else decide (Upper c) == positive

def Member (a : Alphabet) (fold positive : Bool) (c : Nat) : Prop :=
  if fold then
    if positive then Image Upper c
    else if a = .sets then ¬Image Upper c else Image (fun d => ¬Upper d) c
  else Upper c ↔ positive = true

theorem upper_iff (ok : Allowed c) :
    upperClass a fold yes c = true ↔ Member a fold yes c := by
  have untrue (p : Prop) [Decidable p] : decide p = false ↔ ¬p :=
    ⟨of_decide_eq_false,decide_eq_false⟩
  rw [upperClass,Member]
  split
  · split
    · exact decide_eq_true_iff.trans upper_image.symm
    · split
      · rw [Bool.not_eq_true',untrue,upper_image]
      · exact ⟨fun _ => negative_image ok,fun _ => rfl⟩
  · cases yes <;> simp only [beq_false,beq_true,Bool.false_eq_true,iff_false,iff_true,
      decide_eq_true_iff,untrue,Bool.not_eq_true']

theorem complement_order :
    upperClass .unicode true false 65 = true ∧
    upperClass .sets true false 65 = false ∧
    upperClass .sets true false 48 = true := ⟨rfl,rfl,rfl⟩

theorem basic_kept (h : Strings.WordPattern.word c = true) :
    Strings.WordPattern.word (canon a fold c) = true := by
  have lower : Strings.WordPattern.word (simple c) = true := by
    rw [simple]
    split
    next cap =>
      exact Strings.WordPattern.word_iff.mpr (Or.inr (Or.inr (Or.inr
        ⟨Nat.add_le_add_right cap.1 32,Nat.add_le_add_right cap.2 32⟩)))
    next =>
      split
      · rfl
      · split
        · rfl
        · exact h
  have upper : Strings.WordPattern.word (legacy c) = true := by
    rw [legacy]
    split
    next low => exact Strings.WordPattern.word_iff.mpr (Or.inr (Or.inl
      ⟨Nat.sub_le_sub_right low.1 32,Nat.sub_le_sub_right low.2 32⟩))
    next => exact h
  cases fold with
  | false => exact h
  | true => cases a with
    | units => exact upper
    | unicode | sets => exact lower

theorem canonical_word (a : Alphabet) (fold : Bool) (c : Nat) :
    word a fold c = Strings.WordPattern.word (canon a fold c) := by
  rw [word]
  cases old : Strings.WordPattern.word c with
  | false => rfl
  | true => rw [basic_kept (a := a) (fold := fold) old];rfl

theorem word_image (ok : Allowed c) :
    word a fold c = yes ↔
      ∃ d, Allowed d ∧ word a fold d = yes ∧ canon a fold d = canon a fold c := by
  constructor
  · exact fun h => ⟨c,ok,h,rfl⟩
  · rintro ⟨d,_,h,eq⟩
    rw [canonical_word,eq] at h
    rw [canonical_word,h]

end JsProof.Objects.RegExpFold
