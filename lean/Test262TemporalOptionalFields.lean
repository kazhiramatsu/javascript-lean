import Test262TemporalDefaultFields
import Test262TemporalEpoch
import ObjectTemporalDurationApply

/-!
Optional ISO fields default at conversion time. The calendar is read
before numeric fields and is limited to missing or the ISO identifier.
Plain times require at least one property. Zoned values require UTC,
with a missing offset or an explicit zero offset.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOptional
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Fixture Site Realm Live Ready)
open TemporalTypes (Bag Part Stored Clean Made Access)
open GeneratorMeta (key V ascii)
open TemporalText (Bound Fresh)
open TemporalRecord (other)

open TemporalTypes (timeKeys lookup scan admissible duration durationKeys validDuration)
open TemporalDefault (patch initial)

def arg (s : Site) : Family :=
  match s.op with
  | .add | .subtract => .duration
  | _ => TemporalLeap.argument s

def known (f : Family) : List Part :=
  match f with
  | .time => timeKeys
  | .dateTime => [.year,.month,.day,.calendar] ++ timeKeys
  | .zonedDateTime => [.year,.month,.day,.calendar,.offset,.timeZone] ++ timeKeys
  | _ => []

def required (f : Family) (xs : Bag) :=
  let date := TemporalDefault.complete xs .dateTime
  match f with
  | .time => !xs.isEmpty
  | .dateTime => date
  | .zonedDateTime => date && (TemporalTypes.lookup .timeZone xs).isSome
  | _ => false

def iso (xs : Bag) : Bool :=
  match TemporalTypes.lookup .calendar xs with
  | none => true
  | some (.text name) => decide (name = ascii "iso8601")
  | _ => false

def civil (f : Family) (xs : Bag) : Option Payload := do
  guard (required f xs && admissible (known f) xs && iso xs &&
    decide (scan xs (TemporalTypes.fields false f) = some .proceed))
  Constrain.finish f (patch xs initial)

structure Civil (f : Family) (xs : Bag) (v : Payload) : Prop where
  fields : required f xs = true
  unique : admissible (known f) xs = true
  calendar : iso xs = true
  numeric : scan xs (TemporalTypes.fields false f) = some .proceed
  result : Constrain.Returned f (patch xs initial) v

theorem civil_fields {f xs v} (ok : civil f xs = some v) : Civil f xs v := by
  obtain ⟨_,h,done⟩ := Exact.next ok
  have guardOk := GeneratorMeta.guarded h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at guardOk
  exact ⟨guardOk.1.1.1,guardOk.1.1.2,guardOk.1.2,guardOk.2,Constrain.returned_iff.mp done⟩

def convert (s : Site) (xs : Bag) : Option Payload :=
  if arg s = .duration then
    if validDuration xs (s.op == .subtract) then some (.duration (duration xs)) else none
  else civil (arg s) xs

inductive Converted (s : Site) (xs : Bag) : Payload → Prop where
  | time : arg s ≠ .duration → Civil (arg s) xs v → Converted s xs v
  | span : arg s = .duration → validDuration xs (s.op == .subtract) = true →
      Converted s xs (.duration (duration xs))

theorem converted {s xs v} (ok : convert s xs = some v) : Converted s xs v := by
  unfold convert at ok
  split at ok
  next span =>
    split at ok
    next good => cases ok; exact .span span good
    next => cases ok
  next time => exact .time time (civil_fields ok)

theorem Converted.valid {s xs v} (h : Converted s xs v) : v.valid = true := by
  cases h with
  | time _ cv => exact cv.result.valid
  | span _ ok =>
    rw [validDuration,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ok.1.2

end JsProof.Test262.TemporalOptional
