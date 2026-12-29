import Test262TemporalPairRead
import ObjectTemporalCivilDifferenceUniform

/-!
The two epoch days are recovered from the branded payloads. For
dates with equal clock readings a change of calendar leaves both
week and default differences unchanged. Guard all duration fields
before exposing them to the helper as JavaScript Numbers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open Difference (fromPayload uniform daysBetween)

def delta (c : Context) (week : Bool) (v z : DateValue) :=
  uniform c.p.kind week (daysBetween c.sub v z)

def arguments (d : Duration) := d.fields.map TemporalConstruct.Literal.integer

def measured (d : Duration) :=
  d.valid && TemporalHelpers.check (.duration d) .duration (arguments d)

structure Measured (d : Duration) : Prop where
  valid : d.valid
  checked : TemporalHelpers.Matches (.duration d) .duration (arguments d)

def labelSafe (v : DateValue) :=
  (TemporalConstruct.Literal.integer v.place.year).safe &&
  (TemporalConstruct.Literal.integer v.place.day).safe

def safe (c : Context) (v z : DateValue) :=
  if c.p.kind = .yearMonth then true
  else (measured (delta c true v z) && measured (delta c false v z)) && (labelSafe v && labelSafe z)

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}


theorem Measured.of_check {d : Duration} (ok : measured d) : Measured d := by
  obtain ⟨yes,fields⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨yes,TemporalHelpers.matches_check fields⟩

theorem suitable (h : safe c v z) (kind : c.p.kind ≠ .yearMonth) (week : Bool) :
    Measured (delta c week v z) := by
  rw [safe,ite_eq_right kind,Bool.and_eq_true] at h
  have h := Bool.and_eq_true_iff.mp h.1
  cases week
  · exact Measured.of_check h.2
  · exact Measured.of_check h.1

theorem unchanged {u₁ u₂ : Payload} (k : c.p.kind ≠ .yearMonth)
    (one : Shift.Valid c.p.system c.p.kind v) (two : Shift.Valid c.p.system c.p.kind z)
    (left : u₁ = v.payload c.p.kind) (right : u₂ = z.payload c.p.kind) (week : Bool) :
    fromPayload c.p.kind week c.sub u₁ u₂ = some (delta c week v z) := by
  rw [left,right]
  exact Difference.physical week c.sub k one two

end JsProof.Test262.TemporalPair
