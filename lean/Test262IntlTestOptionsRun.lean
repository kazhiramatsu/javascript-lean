import Test262IntlTestOptionsRead
import Test262IntlTestStringChanges
import ObjectIntlTestOptionsHarness
import ObjectIntlTestOptionsFlags

/-!
The source selects a complete helper trace. Prove the generated
uppercase negatives using shared Unicode casing and keep clock, locale
and matched pattern constraints quantified in the result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTestOptions
open Values Objects


open Intl.TestOptions
open Intl.Options (ascii)

def upper : TextKey → Text
  | .caseFirst => ascii "UPPER"
  | .field .weekday | .field .era => ascii "NARROW"
  | .field .zone => ascii "SHORT"
  | .field _ => ascii "2-DIGIT"

def Changed (k : TextKey) :=
  Strings.Casing.Transformed .upper (ascii k.first) (upper k) ∧ upper k ≠ ascii k.first

theorem changed (k : TextKey) : Changed k := by
  constructor
  · apply Strings.Casing.transform_iff.mp
    cases k with
    | caseFirst => kernel_rfl
    | field c => cases c <;> simp only [upper, TextKey.first] <;> kernel_rfl
  · cases k with
    | caseFirst => decide
    | field c => cases c <;> simp only [upper, TextKey.first] <;> decide

def count : Site → Nat
  | .flag k => if k.noReturn then 4 else 5
  | .text k => k.tests.length + 6

def run : Site → Bool
  | .flag k => decide ((requests k).length = count (.flag k))
  | .text k => (trials k (upper k)).all (checks k)

def Ran : Site → Prop
  | .flag k => (requests k).length = count (.flag k) ∧ ∀ x ∈ requests k, FlagPassed k x
  | .text k => Changed k ∧ Whole k (upper k)

theorem ran {s : Site} (ok : run s = true) : Ran s := by
  cases s with
  | flag k => exact ⟨of_decide_eq_true ok,fun _ _ => flagPassed ..⟩
  | text k => exact ⟨changed _,whole ok⟩

def verify (p : Program) := decide (p ≠ []) && p.all run

structure Passed (p : Program) : Prop where
  minusOne : NumberText.render (.ofInt (-1)) = some (ascii "-1")
  nonempty : p ≠ []
  each : ∀ k ∈ p, Ran k

theorem verified {p} (yes : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at yes
  exact ⟨IntlTestString.minusOne.1,yes.1,fun k mem => ran (yes.2 k mem)⟩
end JsProof.Test262.IntlTestOptions
