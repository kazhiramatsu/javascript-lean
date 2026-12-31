import ObjectIntlSystemDigitsSpread
import ObjectIntlRoundSetup
import Test262IntlLanguageTagsLoop
import Test262NumberText

/-!
The loop starts with positive zero, ends after the ten single-digit values,
and feeds the exact binary64 result to the decimal rounding algorithm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SystemDigits
open Values (Number Text)
open Test262.NumberText (render)
open Test262.IntlLanguageTags (increment increases)

def settings : Round.Settings :=
  ⟨({} : Digits.Input).parts .decimal,.halfExpand,1,false,false⟩

def spelling (i : Nat) : Text := [48+i]
def whole (i : Nat) : Round.Body := ⟨spelling i,[]⟩

def exactRound (i : Nat) : Bool :=
  match Round.format settings (spelling i) with
  | none => false
  | some out => decide (out.negative = false ∧ out.body = whole i)

def good (i : Nat) :=
  decide (render (.ofNat i) = some (spelling i)) &&
  decide (Round.parse (spelling i) = some ⟨false,i,0⟩) && exactRound i

theorem goods : indices.all good = true := by kernel_rfl

def showDigit (a : Alphabet) (x : Number) : Option Text := do
  let raw ← render x
  let y ← Round.format settings raw
  let ⟨false,⟨[n],[]⟩⟩ := y | none
  if Round.digit n then some (Text.encode (a.symbol (n-48))) else none

structure Step (a : Alphabet) (i : Nat) : Prop where
  guard : (Number.ofNat i).le (.ofNat 9) = true
  next : increment (.ofNat i) = some (.ofNat (i+1))
  single : render (.ofNat i) = some (spelling i)
  decimal : Round.Exact (spelling i) ⟨false,i,0⟩
  output : Round.Formatted settings (spelling i) ⟨false,whole i⟩
  actual : showDigit a (.ofNat i) = some (digit a i)

theorem bound {i : Nat} (inside : i ∈ indices) : i ≤ 9 :=
  of_decide_eq_true ((Values.checked_all (fun n => decide (n ≤ 9)) indices).mp rfl i inside)

theorem step (a : Alphabet) (i : Nat) (inside : i ∈ indices) : Step a i := by
  have le := bound inside
  have small : i+1 ≤ 2^53 := Nat.le_trans (Nat.succ_le_succ le) (by decide)
  have hit := (Values.checked_all good indices).mp goods i inside
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hit
  have eq : Round.format settings (spelling i) = some ⟨false,whole i⟩ := by
    obtain ⟨_,exactly⟩ := hit
    unfold exactRound at exactly
    cases res : Round.format settings (spelling i) with
    | none => rw [res] at exactly; contradiction
    | some y =>
      rw [res] at exactly
      have same : y.negative = false ∧ y.body = whole i := of_decide_eq_true exactly
      cases y
      rw [← same.1,← same.2]
  refine ⟨?_,increases small,hit.1.1,Round.parsed hit.1.2,Round.formatted eq,?_⟩
  · rw [Number.natural_le_bound _ (by decide)]
    exact decide_eq_true le
  · have cp : Round.digit (48+i) = true := decide_eq_true
      ⟨Nat.le_add_right _ _,Nat.add_le_add_left le 48⟩
    unfold showDigit
    rw [hit.1.1]
    simp only [Option.bind_eq_bind,Option.bind_some,eq]
    change (if Round.digit (48+i) then some (Text.encode (a.symbol ((48+i)-48))) else none) = _
    rw [ite_eq_left cp,Nat.add_sub_cancel_left]
    rfl

theorem stop : (Number.ofNat 10).le (.ofNat 9) = false := by
  rw [Number.natural_le_bound _ (by decide)]
  rfl

end JsProof.Objects.Intl.SystemDigits
