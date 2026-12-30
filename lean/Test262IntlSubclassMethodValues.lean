import ObjectIntlSubclassMethodRun
import ObjectDateCanonical
import ObjectDateCallNow
import Test262NumericText
import Test262Reflexivity

/-!
The Date inputs occupy object positions 8 and 9, with the single intervening
Date.now result kept symbolic. Prove the canonical parse and both TimeClips.
Check exact binary64 rounding of the three-digit fractional literal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSubclassMethod
open Values Objects


open Intl.SubclassMethod
open Intl.Options (ascii)
open Dates
open Dates.CallNow (Reading)

abbrev Program := Family
def number (x : Number) : Objects.Value := .primitive (.number x)
def decimal := Number.fromMagnitude true 0x40fe240c9fbe76c9
def atom := "123456.789"
def whenText := "1989-11-09T17:57:00Z"
def stamp : Int := 626637420000

def items (now : Reading) : Program → List Objects.Value
  | .getter .collator => ["A","C","E","B","D","F"].map fun s => .primitive (.text (ascii s))
  | .getter .number => [number .posZero,number (.ofNat 1),number (.ofInt (-1)),number decimal,
      number .negInfinity,number .nan]
  | .getter .date => [.object 8,number (.ofInt now.milliseconds),.object 9]
  | .plural => [number (.ofNat 1),number (.ofNat 5),number (.ofNat 12)]

def Evaluated (now : Reading) : Program → Prop
  | .getter .date => Dates.Canonical.Parsed (ascii whenText) (.finite stamp) ∧
    TimeClip.Clips .posZero (.finite 0) ∧ TimeClip.Clips (.ofInt stamp) (.finite stamp) ∧
    TimeClip.Clips (.ofInt now.milliseconds) (.finite now.milliseconds)
  | .getter .number => (NumericText.toNumber (ascii atom)).map Number.negate = some decimal
  | _ => True

theorem parsed : Dates.Canonical.Parsed (ascii whenText) (.finite stamp) :=
  Dates.Canonical.parsed (by kernel_rfl)

theorem rounded : (NumericText.toNumber (ascii atom)).map Number.negate = some decimal := by
  kernel_rfl

def verify (p : Program) :=
  decide ((items ⟨0,Epoch.clipped 0⟩ p).length ≤ Arrays.maxLength)

def Passed (p : Program) := ∀ now : Reading, Evaluated now p ∧ Compared p (items now p)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  intro now
  constructor
  · cases p with
    | getter s =>
      cases s with
      | collator => exact True.intro
      | number => exact rounded
      | date => exact ⟨parsed,TimeClip.run_iff.mp TimeClip.zero.2,parsed.clipped,
          TimeClip.run_iff.mp (TimeClip.exact now.valid)⟩
    | plural => exact True.intro
  · apply compared
    have length : (items now p).length = (items ⟨0,Epoch.clipped 0⟩ p).length := by
      cases p with
      | getter s => cases s <;> rfl
      | plural => rfl
    rw [length]
    exact of_decide_eq_true ok

end JsProof.Test262.IntlSubclassMethod
