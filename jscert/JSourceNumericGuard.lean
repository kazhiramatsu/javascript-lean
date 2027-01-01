import JNumbers
import Test262NumericInvalid

/-! A conservative repair at the StringNumericLiteral boundary.
The two new rejections are lexical. They do not upgrade ES5 hexadecimal
syntax to later binary/octal forms or select a new Unicode edition. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Test262
set_option exponentiation.threshold 4096

theorem NumberInput.flags (s : Text) :
    malformedNumberText s = true ↔
      95 ∈ s ∨ (43,45) ∈ s.zip s.tail := by
  rw [malformedNumberText,Bool.or_eq_true,List.contains_iff_mem,List.contains_iff_mem]

theorem NumberInput.preserved {s : Text} (digitSeparators : 95 ∉ s)
    (repeatedSign : (43,45) ∉ s.zip s.tail) :
    fromText s = fromTextUnchecked s := by
  exact ite_eq_right (fun e => ((NumberInput.flags s).mp e).elim digitSeparators repeatedSign)

theorem NumberInput.rejected {s : Text} (h : malformedNumberText s = true) :
    fromText s = .nan := ite_eq_left h

theorem NumberInput.exact_change {s : Text} :
    fromText s ≠ fromTextUnchecked s ↔
      (95 ∈ s ∨ (43,45) ∈ s.zip s.tail) ∧ fromTextUnchecked s ≠ .nan := by
  rw [← NumberInput.flags,fromText]
  split
  next h => exact ⟨fun e => ⟨h,Ne.symm e⟩,fun e => Ne.symm e.2⟩
  next h => exact ⟨fun e => False.elim (e rfl),fun e => False.elim (h e.1)⟩

theorem NumberInput.underscore {s : Text} (hit : 95 ∈ s) :
    fromText s = .nan :=
  NumberInput.rejected ((NumberInput.flags s).mpr (.inl hit))

/-- No bound is needed in the port. The existing Test262 reader only
supplies a result on the domain covered by its own rounding budget. -/
theorem NumberInput.underscore_agrees {s : Text} (hit : 95 ∈ s) (budget : s.length ≤ 1024) :
    NumericText.toNumber s = some (fromText s) ∧ toNum (.text s) = .nan := by
  have modern := NumericText.Invalid.number NumericText.Invalid.underscore hit budget
  rw [toNum,NumberInput.underscore hit]
  exact ⟨modern,rfl⟩

theorem NumberInput.sign_pair (before after : Text) :
    fromText (before ++ 43 :: 45 :: after) = .nan := by
  apply NumberInput.rejected
  apply (NumberInput.flags _).mpr
  right
  induction before with
  | nil => exact .head _
  | cons c cs ih =>
    cases cs with
    | nil => exact .tail _ ih
    | cons d ds => exact .tail _ ih

theorem NumberInput.digit {n : Nat} {u : Nat} (h : u ∈ (Nat.toDigits 10 n).map Char.toNat) :
    48 ≤ u ∧ u ≤ 57 := by
  obtain ⟨c,inside,rfl⟩ := List.mem_map.mp h
  have d := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide) inside
  rw [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at d
  exact ⟨UInt32.le_iff_toNat_le.mp d.1,UInt32.le_iff_toNat_le.mp d.2⟩

theorem NumberInput.digits (n : Nat) :
    malformedNumberText ((Nat.toDigits 10 n).map Char.toNat) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  rcases (NumberInput.flags _).mp hit with h | h
  · exact (by decide : ¬ 95 ≤ 57) (NumberInput.digit h).2
  · exact (by decide : ¬ 48 ≤ 43) (NumberInput.digit (List.of_mem_zip h).1).1

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.NumberInput.flags
#print axioms JsProof.JSCert.Source.NumberInput.preserved
#print axioms JsProof.JSCert.Source.NumberInput.rejected
#print axioms JsProof.JSCert.Source.NumberInput.exact_change
#print axioms JsProof.JSCert.Source.NumberInput.underscore
#print axioms JsProof.JSCert.Source.NumberInput.underscore_agrees
#print axioms JsProof.JSCert.Source.NumberInput.sign_pair
#print axioms JsProof.JSCert.Source.NumberInput.digit
#print axioms JsProof.JSCert.Source.NumberInput.digits
