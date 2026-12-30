import ObjectTemporalStringPrecisionPeriod

/-!
An explicit calendar tag makes the reference day of a year-month and
the reference year of a month-day visible. ISO-only short forms omit
both. The duration branch keeps explicit calendar units separate.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.StringPrecision
open Values (Number Text)
open Objects.Temporal.Options (Measure Field ascii)
open Objects.Temporal.Rounding (Mode)
open Render (Precision decimal)

inductive Annotation where
  | implicitISO | explicitISO | criticalISO
  deriving Lean.ToExpr, DecidableEq

def annotation (value : Option Text) : Option Annotation :=
  match value with
  | none => some .implicitISO
  | some v =>
    if v = ascii "critical" then some .criticalISO
    else if v = ascii "always" then some .explicitISO
    else if v = ascii "auto" ∨ v = ascii "never" then some .implicitISO
    else none

def marked (a : Annotation) (v : Payload) : Option Text := do
  let base ← match v with
    | .yearMonth d | .monthDay d => some (Render.date d)
    | .date .. | .dateTime .. | .zonedUTC .. => Render.encode .auto v
    | _ => none
  match a with
  | .implicitISO => none
  | .criticalISO => return base ++ ascii "[!u-ca=iso8601]"
  | .explicitISO => return base ++ ascii "[u-ca=iso8601]"

structure Setting where
  precision : Render.Precision
  mode : Mode
  calendar : Annotation
  deriving Lean.ToExpr

def printValue (cfg : Setting) (v : Payload) (s : Text) : Bool :=
  match v with
  | .duration d => decide (cfg.calendar = .implicitISO ∧
      displayDuration cfg.precision cfg.mode d = some s)
  | _ =>
    if cfg.calendar = .implicitISO then Render.render cfg.precision cfg.mode v s
    else decide (cfg.precision = .auto ∧ marked cfg.calendar v = some s)

inductive Printed (c : Setting) (v : Payload) (s : Text) : Prop where
  | temporal : c.calendar = .implicitISO →
      Render.Displayed c.precision c.mode v s → Printed c v s
  | extended : c.calendar ≠ .implicitISO → c.precision = .auto →
      marked c.calendar v = some s → Printed c v s
  | span {d} : v = .duration d → c.calendar = .implicitISO →
      displayDuration c.precision c.mode d = some s → Printed c v s

theorem printed {c v s} (ok : printValue c v s = true) : Printed c v s := by
  unfold printValue at ok
  split at ok
  · obtain ⟨tag,exact⟩ := of_decide_eq_true ok
    exact .span rfl tag exact
  · split at ok
    · rename_i no
      exact .temporal no (Render.displayed ok)
    · rename_i tag
      obtain ⟨auto,exact⟩ := of_decide_eq_true ok
      exact .extended tag auto exact

theorem fixed {m d p s} (step : p ≠ Render.Precision.minute ∧ p ≠ .auto ∧ p ≠ .nano)
    (ok : displayDuration p m d = some s) :
    ∃ k r, Rounding.step p.measure = some k ∧ Balanced m d k r ∧ period p r = s := by
  have base : displayDuration p m d =
      (Rounding.step p.measure).bind (fun k => (rounded m d k).map (period p)) := by
    cases p <;> first | rfl | exact False.elim (step.1 rfl) |
      exact False.elim (step.2.1 rfl) | exact False.elim (step.2.2 rfl)
  rw [base] at ok
  cases h : Rounding.step p.measure with
  | none => rw [h] at ok; cases ok
  | some k =>
    rw [h] at ok
    change (rounded m d k).map (period p) = some s at ok
    cases eq : rounded m d k with
    | none => rw [eq] at ok; cases ok
    | some r =>
      rw [eq] at ok
      exact ⟨_,_,rfl,balanced (Rounding.step_pos h) eq,Option.some.inj ok⟩

end JsProof.Objects.Temporal.StringPrecision
