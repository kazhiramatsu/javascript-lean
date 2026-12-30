import ObjectRegExpEscapeTable
import ObjectRegExpUnit
import Test262NumericText

/-! Relate the table implementation to the existing, independently
specified unit predicates. The space class includes LineTerminator.
A supplementary scalar and both of its surrogate units are outside
all three positive predicates. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Objects.EscapedClasses
open Values (Text)
open JsProof.RegExp.Property (Packed Block Atom text)
open RegExpFold (Alphabet)
open JsProof.Test262.Unicode (Ranges)


def Kind.test : Kind → Nat → Bool
  | .digit => RegExpUnit.Atom.digit.accept
  | .space => Test262.NumericText.space
  | .word => RegExpUnit.Atom.wordChar.accept

theorem single (a n : Nat) : decide (a ≤ n ∧ n ≤ a) = decide (n = a) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun h => Nat.le_antisymm h.2 h.1,fun h => h ▸ ⟨Nat.le_refl _,Nat.le_refl _⟩⟩

theorem sameNat (n a : Nat) : decide (n = a) = (n == a) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact ⟨fun h => h ▸ Nat.beq_refl _, Nat.eq_of_beq_eq_true⟩

theorem either_true {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

theorem adjacent (a n : Nat) : decide (a ≤ n ∧ n ≤ a+1) = (n == a || n == a+1) := by
  apply Bool.eq_iff_iff.mpr
  rw [← sameNat,← sameNat,decide_eq_true_eq,either_true,decide_eq_true_eq,
    decide_eq_true_eq]
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le h.2 with equal | equal
    · exact .inl (Nat.le_antisymm (Nat.le_of_lt_succ equal) h.1)
    · exact .inr equal
  · rintro (rfl | rfl)
    · exact ⟨Nat.le_refl _,Nat.le_succ _⟩
    · exact ⟨Nat.le_succ _,Nat.le_refl _⟩

theorem Kind.direct (k : Kind) (u : Nat) : k.table.contains u = k.test u := by
  rw [k.lookup]
  cases k with
  | digit => rw [Kind.segments,covered,covered,Bool.or_false]; rfl
  | word =>
    simp only [Kind.segments,covered,Bool.or_false,single,Kind.test,RegExpUnit.Atom.accept,
      Strings.WordPattern.word]
    apply Bool.eq_iff_iff.mpr
    simp only [either_true,decide_eq_true_eq]
  | space =>
    simp only [Kind.segments,covered,Bool.or_false,single,sameNat,Kind.test,
      Test262.NumericText.space,Bool.or_assoc]
    rw [adjacent 0x2028,Bool.or_assoc]

theorem Kind.no_surrogate (k : Kind) (l : 0xd800 ≤ n) (u : n < 0xe000) :
    k.table.contains n = false :=
  RegExp.Property.outside_sound (by cases k <;> decide) l (Nat.le_of_lt_succ u)

theorem Kind.no_supplementary (k : Kind) (l : 0x10000 ≤ n) (u : n < 0x110000) :
    k.table.contains n = false :=
  RegExp.Property.outside_sound (by cases k <;> decide) l (Nat.le_of_lt_succ u)

end JsProof.Objects.EscapedClasses
