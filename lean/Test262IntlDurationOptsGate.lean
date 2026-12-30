import Test262IntlDurationOptsSchedule

/-!
Bound the data premise precisely. A true TwoDigitHours bit does not make the first hours construction throw. It changes the returned style on trial 37, after all date trials, before any other time-unit test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationOpts
open Values Objects


open Intl.Duration (Axis)
open Intl.Options (ascii)
open Intl.TestString (Input)
open Intl.Options.Choice (textValue)

def wrong := ascii "2-digit"
def call (answer : Text) := invocation .hours (.text first) answer
def gate (two : Bool) := (call first).test two

theorem gate_iff (two : Bool) : gate two = true ↔ two = false := by
  cases two
  · exact iff_of_true (by kernel_rfl) rfl
  · exact iff_of_false (by rw [show gate true = false by kernel_rfl];decide) (by decide)

theorem hours (two : Bool) : (call (if two then wrong else first)).Passed two := by
  apply IntlDurationStyles.passed
  cases two <;> kernel_rfl

theorem check_dates : ∀ k ∈ dates, Ran k true := by
  have ok : dates.all (fun k => run k true) = true := by kernel_rfl
  exact fun k mem => ran ((checked_all _ _).mp ok k mem)

structure Different : Prop where
  before : ∀ k ∈ dates, Ran k true
  index : count dates + 1 = 37
  input : (tasks .hours).head? = some ⟨.text first,.success first⟩
  actual : (call wrong).Passed true
  read : Reads .hours (.text first) (Intl.Options.names .duration)
  mismatch : wrong ≠ first
  failed : checks true .hours ⟨.text first,.success first⟩ = false

theorem different : Different :=
  ⟨check_dates,rfl,rfl,hours true,reads _ rfl _,by decide,by kernel_rfl⟩

end JsProof.Test262.IntlDurationOpts
