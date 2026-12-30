import Test262IntlDurationPrecisionRound
import Test262IntlDurationClockRun
import ObjectIntlRoundCompose

/-!
ECMA-402 (2026) §§13.5.7, 13.5.11–12, 16.5.4 and 16.5.16. Neither the mathematical seconds operand nor the helper's finite nonzero StringIntlMV undergoes conversion to Number. Contrast the exact result with an additional, hypothetical Number conversion, without assuming any engine's internal implementation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPrecision
open Values Objects


open Intl.Duration Intl.Duration.Render
open Intl.Options (ascii)
open IntlDurationStyles (object)
open JsProof.Objects.Intl
set_option maxHeartbeats 1100000

def values : Record := {seconds:=10000000,nanoseconds:=1}

def slots : Styles.Slots :=
  ⟨.digital,Styles.ordered.map (fun k => (k,match k with
    | .hours => ⟨.numeric,.always⟩
    | .minutes | .seconds => ⟨.twoDigit,.always⟩
    | .milliseconds | .microseconds | .nanoseconds => ⟨.fractional,.auto⟩
    | _ => ⟨.short,.auto⟩)),none⟩

theorem configured : Styles.resolve (object (IntlDurationClock.options .precise)) false =
    some ⟨Intl.Options.names .duration,.ok slots⟩ := by kernel_rfl

theorem operand :
    Spec.fraction slots values = 1 ∧ Spec.seconds slots values = 10000000000000001 ∧
    Helper.decimal billion (Helper.aggregate values) = unrounded ∧
    Helper.parsed unrounded = some (Spec.seconds slots values) ∧
    Helper.parsed adjacent = some (Spec.seconds slots values + 1) := by
  exact ⟨rfl,rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

def secondsPart (n : Nat) := Piece.number
  ⟨ascii "second",.twoDigit,↑n,false,true,some (0,9)⟩

def plan (n : Nat) : Plan :=
  ⟨.short, [[.number ⟨ascii "hour",.numeric,0,false,false,none⟩,.separator [58],
    .number ⟨ascii "minute",.twoDigit,0,false,true,none⟩,.separator [58],secondsPart n]]⟩

theorem computed : Spec.build colon slots values = plan 10000000000000001 := by kernel_rfl

theorem public_helper (engine : Compound.Power.Engine) (power : Compound.Power.ExactAt engine 10 9) :
    ∃ t, Helper.read slots = some t ∧ Helper.evaluate engine t values = some (Spec.build colon slots values) := by
  have valid : Render.check slots values = true := by kernel_rfl
  rw [Render.check] at valid
  cases h : Helper.read slots with
  | none => rw [h] at valid;cases valid
  | some t =>
    rw [h] at valid
    exact ⟨t,rfl,(Helper.matches_engine (fun _ => power)).trans (of_decide_eq_true valid)⟩

def Printed (n : Nat) (s : Text) :=
  ∃ raw, Round.Fixed .trunc ⟨false,n,9⟩ ⟨0,9⟩ 1 raw ∧ (raw.layout 2 false).code = s

theorem projected :
    Printed 10000000000000001 unrounded ∧ Printed 10000000000000002 adjacent := by
  constructor
  · exact ⟨_,Round.fixedDone _ _ _ (Nat.succ_pos _),by kernel_rfl⟩
  · exact ⟨_,Round.fixedDone _ _ _ (Nat.succ_pos _),by kernel_rfl⟩

def clock (s : Text) := ascii "0:00:" ++ s

theorem contrast :
    Spec.build colon slots values = plan 10000000000000001 ∧
    Helper.parsed unrounded = some (Spec.seconds slots values) ∧
    Printed 10000000000000001 unrounded ∧
    RoundMV.Stable ⟨false,10000000000000001,-9⟩ rounded ∧
    NumberText.render rounded = some adjacent ∧
    Helper.parsed adjacent = some (Spec.seconds slots values + 1) ∧
    Printed 10000000000000002 adjacent ∧ clock unrounded ≠ clock adjacent :=
  ⟨computed,operand.2.2.2.1,projected.1,bridge.1,nearest,operand.2.2.2.2,projected.2,
    by decide +kernel⟩

end JsProof.Test262.IntlDurationPrecision
