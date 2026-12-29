import Test262TemporalFactoryOptionSyntax

/-!
Require a complete set of ISO fields. A MonthDay with a month code
uses 1972 as its reference year. The zoned path admits only UTC and
an absent or matching explicit zero offset. Preserve every time field.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalOverflow (Item Held Made Backed factoryOK)
open TemporalTypes (Global TypeErrorInfo)
open TemporalStringOption (Expected Clear V)
open Values (Text Number)

open TemporalDefault (initial patch)
open Constrain (finish Returned)

def zoned (xs : TemporalTypes.Bag) := TemporalTypes.admissible
  (.timeZone :: .offset :: TemporalDefault.dateKeys .zonedDateTime) xs &&
  (TemporalTypes.lookup .timeZone xs).any (fun v => match v with
    | .text x => decide (x = ascii "UTC")
    | _ => false) &&
  (TemporalTypes.lookup .offset xs).all (fun v => match v with
    | .text x => decide (x = ascii "+00:00")
    | _ => false)

def monthDay (xs : TemporalTypes.Bag) : Option Payload := do
  guard (TemporalTypes.admissible [.monthCode,.day] xs)
  let m ← TemporalRecord.month xs
  let d ← TemporalRecord.day xs
  finish .monthDay ⟨Constrain.date ⟨1972,m,d⟩,{}⟩

def fields (f : Family) (xs : TemporalTypes.Bag) : Option Payload :=
  match f with
  | .monthDay => monthDay xs
  | .zonedDateTime =>
    if zoned xs then finish .zonedDateTime (patch xs initial) else none
  | _ => TemporalDefault.fields f false xs initial

inductive FromFields (xs : TemporalTypes.Bag) : Family → Payload → Prop where
  | ordinary {f v} : f ≠ .monthDay → f ≠ .zonedDateTime →
      TemporalDefault.Regulated f false xs initial v → FromFields xs f v
  | month {m d v} : TemporalTypes.admissible [.monthCode,.day] xs = true →
      TemporalRecord.month xs = some m → TemporalRecord.day xs = some d →
      Returned .monthDay ⟨Constrain.date ⟨1972,m,d⟩,{}⟩ v → FromFields xs .monthDay v
  | utc {v} : zoned xs = true →
      Returned .zonedDateTime (patch xs initial) v → FromFields xs .zonedDateTime v

variable {f : Family} {xs : TemporalTypes.Bag} {v : Payload}

theorem record (ok : fields f xs = some v) : FromFields xs f v := by
  unfold fields at ok
  split at ok
  · unfold monthDay at ok
    obtain ⟨_,keys,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,m,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,d,out⟩ := Assign.bind_some_iff.mp ok
    unfold guard at keys
    split at keys
    · exact .month (by assumption) m d (Constrain.returned_iff.mp out)
    · cases keys
  · split at ok
    · exact .utc (by assumption) (Constrain.returned_iff.mp ok)
    · cases ok
  · exact .ordinary (by assumption) (by assumption) (TemporalDefault.regulated ok)

theorem FromFields.valid (h : FromFields xs f v) : v.valid = true := by
  cases h with
  | ordinary _ _ r => exact r.result.valid
  | month _ _ _ r | utc _ r => exact r.valid

end JsProof.Test262.TemporalFactoryOption
