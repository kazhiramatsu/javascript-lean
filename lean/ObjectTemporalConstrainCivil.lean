import ObjectTemporalConstrainBounds
import ObjectAssignPlan

/-!
A civil coordinate for ISO 8601 values. Empty date and time parts
are represented by fixed defaults only when the result discards
them. PlainYearMonth uses reference day 1 and PlainMonthDay uses
reference year 1972. The UTC projection checks the inverse equation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Constrain
open Rounding (Civil)
open Values (Number Text)

open Rounding (utc)

def toCivil : Payload → Option Civil
  | .date d | .yearMonth d | .monthDay d => some ⟨d,{}⟩
  | .dateTime d t => some ⟨d,t⟩
  | .time t => some ⟨⟨1972,1,1⟩,t⟩
  | .zonedUTC n => utc n
  | _ => none

theorem utc_input {ns a} (h : toCivil (.zonedUTC ns) = some a) :
    a.date.dateTime a.time = true ∧ a.epoch = ns := Rounding.utc_exact h

def output (a : Civil) : Family → Option Payload
  | .date => some (.date a.date)
  | .dateTime => some (.dateTime a.date a.time)
  | .time => some (.time a.time)
  | .monthDay => some (.monthDay {a.date with year := 1972})
  | .yearMonth => some (.yearMonth {a.date with day := 1})
  | .zonedDateTime =>
    if a.date.dateTime a.time then some (.zonedUTC a.epoch) else none
  | _ => none

def finish (f : Family) (a : Civil) : Option Payload := do
  let v ← output a f
  guard v.valid
  return v

structure Returned (f : Family) (a : Civil) (v : Payload) : Prop where
  made : output a f = some v
  family : v.family = f
  valid : v.valid = true

variable {f : Family} {a : Civil} {v : Payload}

theorem returned_iff : finish f a = some v ↔ Returned f a v := by
  constructor
  · intro made
    obtain ⟨v,eq,ok⟩ := Assign.bind_some_iff.mp made
    obtain ⟨_,valid,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    unfold guard at valid
    split at valid
    · refine ⟨eq,?_,by assumption⟩
      cases f <;> rw [output] at eq <;> try cases eq <;> rfl
      split at eq <;> cases eq
      rfl
    · cases valid
  · intro h
    rw [finish,h.made]
    dsimp only [Bind.bind,Option.bind]
    rw [h.valid]
    rfl

theorem Returned.utc {ns} (h : Returned .zonedDateTime a (.zonedUTC ns)) :
    a.date.dateTime a.time = true ∧ a.epoch = ns ∧ validInstant ns = true := by
  have y := h.made
  rw [output] at y
  split at y
  · cases y; exact ⟨by assumption,rfl,h.valid⟩
  · cases y

theorem Returned.unique {u} (x : Returned f a v) (y : Returned f a u) : v = u :=
  Option.some.inj (x.made.symm.trans y.made)

end JsProof.Objects.Temporal.Constrain
