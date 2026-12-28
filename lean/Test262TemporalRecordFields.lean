import Test262TemporalWrong
import Test262TemporalText
import ObjectTemporalCalendarExtract

/-!
Resolve a month code to its ISO month, taking the time at midnight
and retaining the reference date for year-month and month-day.
This success fragment requires values already inside the calendar
range. It makes no claim about clamping out-of-range fields.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRecord
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Operand Shared Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalText (Bound Expect)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {w u z : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}

def withCalendar (id : Text) (xs : Bag) : Bag := (.calendar,.text id)::xs

def allowed : Family → List Part
  | .monthDay => [.monthCode,.day]
  | .yearMonth => [.monthCode,.year]
  | .date | .dateTime => [.monthCode,.year,.day]
  | .zonedDateTime => [.monthCode,.year,.day,.timeZone]
  | _ => []

def month (xs : Bag) : Option Nat := do
  let some (.text [77,a,b]) := TemporalTypes.lookup .monthCode xs | none
  guard (48 ≤ a ∧ a ≤ 57 ∧ 48 ≤ b ∧ b ≤ 57)
  let m := (a - 48) * 10 + (b - 48)
  guard (1 ≤ m ∧ m ≤ 12)
  return m

def year (xs : Bag) : Option Int := do
  let some (.int y) := TemporalTypes.lookup .year xs | none
  return y

def day (xs : Bag) : Option Nat := do
  let some (.int d) := TemporalTypes.lookup .day xs | none
  guard (0 < d)
  return d.toNat

def coordinates (f : Family) (xs : Bag) : Option Date := do
  let y ← if f = .monthDay then some 1972 else year xs
  let m ← month xs
  let d ← if f = .yearMonth then some 1 else day xs
  let date : Date := ⟨y,m,d⟩
  guard date.valid
  if f = .zonedDateTime then
    let some (.text zone) := TemporalTypes.lookup .timeZone xs | none
    guard (zone = ISO.utcId)
  return date

def encode (f : Family) (d : Date) :=
  let tags : ISO.Tags := {calendar := some ISO.isoId, zone := if f = .zonedDateTime then some ISO.utcId else none}
  ISO.encode {date := some d} tags f

def decode (f : Family) (xs : Bag) : Option ISO.Reading :=
  if TemporalTypes.admissible (allowed f) xs &&
      decide (TemporalTypes.scan xs (TemporalTypes.fields false f) = some .proceed) then
    match coordinates f xs with
    | some d =>
      match encode f d with
      | some v => if v.payload.family = f ∧ v.payload.valid = true then some v else none
      | none => none
    | none => none
  else none

structure Decoded (f : Family) (xs : Bag) (v : ISO.Reading) : Prop where
  permitted : TemporalTypes.admissible (allowed f) xs = true
  sequence : TemporalTypes.scan xs (TemporalTypes.fields false f) = some .proceed
  result : ∃ d, coordinates f xs = some d ∧ encode f d = some v
  family : v.payload.family = f
  valid : v.payload.valid = true

theorem decoded (ok : decode f xs = some val) : Decoded f xs val := by
  unfold decode at ok
  split at ok <;> try cases ok
  next accepted =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at accepted
    split at ok <;> try cases ok
    next d hit =>
      split at ok <;> try cases ok
      next v got =>
        split at ok <;> try cases ok
        next valid =>
          exact ⟨accepted.1,accepted.2,⟨d,hit,got⟩,valid.1,valid.2⟩

theorem Decoded.run (h : Decoded f xs val) : decode f xs = some val := by
  obtain ⟨keys,scan,⟨d,hit,got⟩,family,valid⟩ := h
  simp only [decode,keys,scan,decide_true,Bool.and_self,ite_true,hit,got,family,valid,and_self]

theorem Decoded.unique {other} (h : Decoded f xs val) (h' : Decoded f xs other) : val = other :=
  Option.some.inj (h.run.symm.trans h'.run)

end JsProof.Test262.TemporalRecord
