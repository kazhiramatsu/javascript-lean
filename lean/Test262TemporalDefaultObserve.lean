import Test262TemporalDefaultRead

/-!
The return value determines the result of every supported
getter, including epochNanoseconds before the Unix epoch. UTC
month and day use the civil date checked by the epoch equation.
Helper assertions also compare the reference year or day.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDefault
open Objects Objects.Temporal Objects.Temporal.Constrain
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalHelpers (Helper)
open Rounding (Civil)

def project (v : Payload) (field : String) : Option Literal := do
  if field = "epochNanoseconds" then
    let .zonedUTC n := v | none
    return .big n
  let a ← toCivil v
  let calendar := v.family = .date ∨ v.family = .dateTime ∨ v.family = .zonedDateTime
  if field = "month" ∧ (calendar ∨ v.family = .yearMonth) then return .integer a.date.month
  if field = "day" ∧ (calendar ∨ v.family = .monthDay) then return .integer a.date.day
  if field = "minute" ∧ (v.family = .time ∨ v.family = .dateTime ∨ v.family = .zonedDateTime)
    then return .integer a.time.minute
  none

def agrees (v : Payload) : Expect → Bool
  | .helper fn fields => TemporalHelpers.check v fn fields
  | .same name expected =>
    expected.safe && decide (project v name = some expected)

inductive Matches (v : Payload) : Expect → Prop where
  | helper {h xs} : TemporalHelpers.Matches v h xs → Matches v (.helper h xs)
  | same {key x} : x.Exact → project v key = some x → Matches v (.same key x)

theorem matched {v e} (h : agrees v e = true) : Matches v e := by
  cases e with
  | helper => exact .helper (TemporalHelpers.matches_check h)
  | same =>
    rw [agrees,Bool.and_eq_true,decide_eq_true_eq] at h
    exact .same (TemporalConstruct.Literal.exact_value h.1) h.2

theorem Matches.unique {v key x y}
    (one : Matches v (.same key x)) (two : Matches v (.same key y)) : x = y := by
  cases one with
  | same _ eq =>
    cases two with
    | same _ eq' => exact Option.some.inj (eq.symm.trans eq')

theorem verified_all {v es} (h : List.all es (agrees v) = true) :
    ∀ e ∈ es, Matches v e := by
  induction es with
  | nil => intro e no; cases no
  | cons e es ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    intro x mem
    cases mem with
    | head => exact matched h.1
    | tail _ later => exact ih h.2 _ later

end JsProof.Test262.TemporalDefault
