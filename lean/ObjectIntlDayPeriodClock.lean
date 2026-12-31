import ObjectIntlDatePrimitive
import Test262Reflexivity
import ValueDomain

/-!
The Script builds every local hour on one civil date. Compute the
Date constructor in the supported UTC host, then recover the exact
time-of-day. The H12 projection is compared to the source's remainder
and logical-or idiom for all 24 inputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DayPeriod
open Dates (Parts)
open Values (Number Text)
open DatePrimitive (millis supported)
set_option exponentiation.threshold 4096

def input (h : Nat) : Parts := ⟨2017,11,12,.ofNat h,0,0,0⟩
def hours := List.range 24
def hour12 (h : Nat) := (h+11)%12 + 1
def sourceHour (h : Nat) := if h%12 = 0 then 12 else h%12
def spelled (n : Nat) : Text := (Nat.toDigits 10 n).map Char.toNat

def valid (h : Nat) :=
  let ms := millis (input h)
  supported (input h) &&
  decide (ms % Dates.dayMs = Int.ofNat h * 3600000) &&
  decide (hour12 h = sourceHour h) &&
  decide (Number.ofNat (h%12) = .posZero ↔ h%12 = 0)

structure Sample (h : Nat) : Prop where
  initialized : DatePrimitive.Built (input h)
  midnight : millis (input h) % Dates.dayMs = Int.ofNat h * 3600000
  display : hour12 h = sourceHour h
  falsy : Number.ofNat (h%12) = .posZero ↔ h%12 = 0

theorem sample {h} (yes : valid h = true) : Sample h := by
  dsimp only [valid] at yes
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at yes
  exact ⟨DatePrimitive.built yes.1.1.1,yes.1.1.2,yes.1.2,yes.2⟩

theorem measured : hours.all valid = true := by kernel_rfl
theorem atHour {h} (hit : h ∈ hours) : Sample h :=
  sample ((Values.checked_all valid hours).mp measured h hit)

end JsProof.Objects.Intl.DayPeriod
