import Test262TemporalStringOptionValue

/-!
Rebalance an integral time duration into hours or minutes and check all ten
fields. An exact total has a positive unit length and no residual fraction.
No relative calendar or time zone is needed for these time coordinates.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open Rounding (Mode)
open TemporalRound (Point)
open Options (Measure)

variable {field : Field} {m : Mode} {u : Text} {a : Point}
  {xs : List Literal} {d r : Duration} {z : Int}

def duration : Point → Option Duration
  | ⟨.duration d,_⟩ => some d
  | _ => none

theorem payload (h : duration a = some d) : a.payload = .duration d := by
  unfold duration at h
  split at h
  · cases h
    rfl
  · cases h

def period (field : Field) (m : Mode) (u : Text) (a : Point) (xs : List Literal) : Bool :=
  (duration a).any fun d => (Options.unitName u).any fun unit =>
    let minutes := decide (field = .largestUnit)
    (!minutes || decide (unit = .minute)) &&
    (Render.roundTime minutes m (if field = .largestUnit then .nanosecond else unit) d).any
      (fun r => TemporalHelpers.check (.duration r) .duration xs)

structure Period (field : Field) (m : Mode) (u : Text) (a : Point)
    (xs : List Literal) (r : Duration) : Prop where
  source : ∃ d unit, a.payload = .duration d ∧ Options.unitName u = some unit ∧
    (field = .largestUnit → unit = .minute) ∧
    Render.ClockResult (decide (field = .largestUnit)) m
      (if field = .largestUnit then .nanosecond else unit) d r
  observed : TemporalHelpers.Matches (.duration r) .duration xs

theorem periodResult (ok : period field m u a xs = true) :
    ∃ r, Period field m u a xs r ∧ r.valid = true := by
  unfold period at ok
  cases input : duration a <;> rw [input] at ok
  · cases ok
  rename_i d
  cases unit : Options.unitName u <;> rw [unit] at ok
  · cases ok
  rename_i k
  simp only [Option.any_some] at ok
  obtain ⟨choice,eq⟩ := Bool.and_eq_true_iff.mp ok
  cases got : Render.roundTime (decide (field = .largestUnit)) m
      (if field = .largestUnit then .nanosecond else k) d <;> rw [got] at eq
  · cases eq
  have good := Render.rounded got
  refine ⟨_,⟨⟨d,k,payload input,unit,?_,good⟩,TemporalHelpers.matches_check eq⟩,good.valid⟩
  intro largest
  rw [largest] at choice
  exact of_decide_eq_true choice

def total (a : Point) (u : Text) (z : Int) :=
  Literal.safe (.integer z) &&
  (duration a).any fun d => (Options.unitName u).any fun unit =>
    (Rounding.step unit).any fun k =>
      decide (d.years = 0 ∧ d.months = 0 ∧ d.weeks = 0 ∧ 0 < k ∧ d.normalized = z * k)

structure Total (a : Point) (u : Text) (z : Int) : Prop where
  exact : Literal.safe (.integer z) = true
  source : ∃ d unit k, a.payload = .duration d ∧ Options.unitName u = some unit ∧
    Rounding.step unit = some k ∧ d.years = 0 ∧ d.months = 0 ∧ d.weeks = 0 ∧
    0 < k ∧ d.normalized = z * k

theorem totalResult (ok : total a u z = true) : Total a u z := by
  obtain ⟨safe,eq⟩ := Bool.and_eq_true_iff.mp ok
  cases input : duration a <;> rw [input] at eq
  · cases eq
  cases unit : Options.unitName u <;> rw [unit] at eq
  · cases eq
  rename_i k
  simp only [Option.any_some] at eq
  cases step : Rounding.step k <;> rw [step] at eq
  · cases eq
  exact ⟨safe,_,_,_,payload input,unit,step,of_decide_eq_true eq⟩

end JsProof.Test262.TemporalStringOption
