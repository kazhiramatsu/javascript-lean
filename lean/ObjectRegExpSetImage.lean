import ObjectRegExpSetAlphabet

/-! Fold the property before taking a complement, intersection
or difference. The positive image is defined using an existential
witness independently of the evaluator. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSetFold
open RegExpFold (Capital Lower)

inductive Property where
  | ascii | any | upper
  deriving Lean.ToExpr, DecidableEq

def Raw : Property → Nat → Prop
  | .ascii,c => c < 128
  | .any,_ => True
  | .upper,c => RegExpFold.Upper c ∨ c = 0x00c9

def Image (p : Property) (ignoreCase : Bool) (c : Nat) : Prop :=
  ∃ d, Allowed d ∧ Raw p d ∧ canon ignoreCase d = canon ignoreCase c

def has (ignoreCase : Bool) (c : Nat) : Property → Bool
  | .ascii => decide (canon ignoreCase c < 128)
  | .any => true
  | .upper =>
      if ignoreCase then decide (Lower (simple c) ∨ simple c = 0x00e9)
      else decide (RegExpFold.Upper c ∨ c = 0x00c9)

theorem unmodified (ok : Allowed c) : Image p false c ↔ Raw p c := by
  constructor
  · rintro ⟨d,_,raw,same⟩
    have eq : d = c := same
    subst d
    exact raw
  · exact fun raw => ⟨c,ok,raw,rfl⟩

theorem ascii_image (ok : Allowed c) : Image .ascii true c ↔ simple c < 128 := by
  constructor
  · rintro ⟨d,_,raw,same⟩
    have prior : RegExpFold.Allowed d := Or.inl raw
    have eq : simple d = simple c := same
    rw [← eq,unchanged_ascii prior]
    exact RegExpFold.folded_ascii prior
  · intro inside
    exact ⟨simple c,.inl (.inl inside),inside,stable ok⟩

theorem upper_image : Image .upper true c ↔ Lower (simple c) ∨ simple c = 0x00e9 := by
  constructor
  · rintro ⟨d,_,raw,same⟩
    have eq : simple d = simple c := same
    rw [← eq]
    rcases raw with up | eq
    · have prior : RegExpFold.Allowed d := by
        rcases up with cap | h
        · exact .inl (Nat.lt_of_le_of_lt cap.2 (by decide))
        · subst d;decide
      rw [unchanged_ascii prior]
      exact Or.inl (RegExpFold.upper_image.mp ⟨d,prior,up,rfl⟩)
    · subst d;exact Or.inr rfl
  · rintro (low|accent)
    · have cap : Capital (simple c - 32) :=
        ⟨Nat.sub_le_sub_right low.1 32,Nat.sub_le_sub_right low.2 32⟩
      have ok : RegExpFold.Allowed (simple c - 32) :=
        Or.inl (Nat.lt_of_le_of_lt cap.2 (by decide))
      refine ⟨_,.inl ok,.inl (.inl cap),?_⟩
      change simple (simple c - 32) = simple c
      rw [unchanged_ascii ok,RegExpFold.simple,ite_eq_left cap]
      exact Nat.sub_add_cancel (Nat.le_trans (by decide : 32 ≤ 97) low.1)
    · exact ⟨0x00c9,.inr (.inl rfl),.inr rfl,accent.symm⟩

theorem membership (ok : Allowed c) : has b c p = true ↔ Image p b c := by
  cases b with
  | false =>
    rw [unmodified ok]
    cases p with
    | any => exact ⟨fun _ => trivial,fun _ => rfl⟩
    | ascii | upper => exact decide_eq_true_iff
  | true =>
    cases p with
    | any => exact ⟨fun _ => ⟨c,ok,trivial,rfl⟩,fun _ => rfl⟩
    | ascii => exact decide_eq_true_iff.trans (ascii_image ok).symm
    | upper => exact decide_eq_true_iff.trans upper_image.symm

end JsProof.Objects.RegExpSetFold
