import Test262TemporalFieldEvents
import ObjectTemporalCarryCompute

/-!
Interpret all four difference options in their explicit forms. When
the requested resolution equals the finest unit of the family and the
increment is one, the exact decomposition has no remainder to round.
For coarser fixed resolutions use signed rounding followed by balancing.
Both paths save representable duration fields.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDifferenceEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open Options (Measure Field)
open Carry (Params Config)
open TemporalDisplayEvents (reads)

/-- Resolve auto only where the explicit smallest unit is no larger
than the default largest unit. Params.read checks that ordering. -/
def largest (f : Family) (x : Text) : Option Text :=
  if x = ascii "auto" then
    match f with
    | .yearMonth => some (ascii "year")
    | .date => some (ascii "day")
    | .instant => some (ascii "second")
    | .time | .zonedDateTime => some (ascii "hour")
    | .dateTime => some (ascii "day")
    | _ => none
  else some x

def parameters (f : Family) (b : Bag) : Option Params := do
  let .text major := b.fetch (ascii "largestUnit") | none
  let .integer inc := b.fetch (ascii "roundingIncrement") | none
  let .text mode := b.fetch (ascii "roundingMode") | none
  let .text minor := b.fetch (ascii "smallestUnit") | none
  guard (1 ≤ inc ∧ inc ≤ 1000000000)
  return ⟨← largest f major,minor,mode,some inc.toNat⟩

def full (f : Family) (cfg : Config) :=
  decide (Precision.defaults f = some cfg.settings.unit ∧ cfg.settings.increment = 1)

def amount (since : Bool) (p : Params) (a b : Payload) : Option Duration := do
  let cfg ← p.read a.family
  guard (ISO.Bounds.refOK a && ISO.Bounds.refOK b)
  if full a.family cfg then Resolution.compute since .largest p.largest a b
  else Carry.compute since p a b

inductive Difference (since : Bool) (p : Params) (a b : Payload) (d : Duration) : Prop where
  | exactUnits {cfg} : Carry.Valid p a.family cfg →
      ISO.Bounds.refOK a = true → ISO.Bounds.refOK b = true →
      Precision.defaults a.family = some cfg.settings.unit → cfg.settings.increment = 1 →
      Resolution.Difference since .largest p.largest a b d → Difference since p a b d
  | rounded : Carry.Difference since p a b d → Difference since p a b d

variable {since : Bool} {p : Params} {a b : Payload} {d : Duration}

theorem calculated (ok : amount since p a b = some d) : Difference since p a b d := by
  obtain ⟨cfg,valid,h⟩ := Exact.next ok
  obtain ⟨_,check,h⟩ := Exact.next h
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded check)
  split at h
  · rename_i exactUnits
    have complete := of_decide_eq_true exactUnits
    exact .exactUnits (Carry.parsed valid) left right complete.1 complete.2 (Resolution.computed h)
  · exact .rounded (Carry.computed h)

theorem Difference.valid (h : Difference since p a b d) : d.valid = true := by
  cases h with
  | exactUnits _ _ _ _ _ step => exact step.valid
  | rounded step => exact step.valid

end JsProof.Test262.TemporalDifferenceEvents
