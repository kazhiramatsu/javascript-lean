import Test262TemporalZoneBagFields

/-!
Read the original bag on the actual prototype chain. The stop branch
has no continuation past the zone conversion. On success, read year and
recover the full civil coordinates from the fixed offset.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBag
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound)

variable {S : Type} {w t : World S} {r : Realm} {d : Civil} {i : ObjectId}
  {x : Text}

structure Before (w : World S) (i : ObjectId) (d : Civil) (x : Text) : Prop where
  noSlot : w.internal i = none
  fields : Access w i (d.bag x) beforeZone .proceed
  zone : TemporalTypes.Seen w i .timeZone (some (.text x))

inductive Convert (w : World S) (i : ObjectId) (d : Civil) (x : Text) :
    ZoneString.Verdict → Prop where
  | rejected : Before w i d x → ZoneString.parse x = some (.invalid fault) →
      Convert w i d x (.invalid fault)
  | accepted : Before w i d x → ZoneString.parse x = some (.valid z) →
      ZoneString.bounded z → Access w i (d.bag x) [.year] .proceed →
      Numeric d x → d.date.dateTime d.clock = true → validInstant (d.ns z) = true →
      d.ns z + zoneNS z = d.date.utc d.clock → Convert w i d x (.valid z)

def allowed (d : Civil) (x : Text) (v : ZoneString.Verdict) :=
  d.admitted x && decide (ZoneString.parse x = some v) &&
    match v with
    | .invalid _ => true
    | .valid z => validInstant (d.ns z)

theorem converted {v : ZoneString.Verdict} (ok : allowed d x v = true)
    (plain : Stored r (d.bag x) i w) (clean : Clean r w) : Convert w i d x v := by
  unfold allowed at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨checks,kind⟩,valid⟩ := ok
  rw [Civil.admitted,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at checks
  have prior : Before w i d x := ⟨plain.2,
    TemporalTypes.access plain clean checks.1.2,plain.read clean .timeZone⟩
  cases v with
  | invalid fault => exact .rejected prior kind
  | valid z =>
    exact .accepted prior kind (ZoneString.accepted kind)
      (TemporalTypes.access plain clean checks.2) (numeric _ _) checks.1.1 valid recover

def trace : ZoneString.Verdict → List Part
  | .invalid _ => beforeZone ++ [.timeZone]
  | .valid _ => TemporalTypes.order false .zonedDateTime

theorem stops {fault} (h : Convert w i d x (.invalid fault)) :
    .year ∉ trace (.invalid fault) ∧ ∀ v, ¬Convert w i d x (.valid v) := by
  cases h with
  | rejected _ eq =>
    refine ⟨by change Part.year ∉ beforeZone ++ [.timeZone]; decide,?_⟩
    intro v good
    cases good with
    | accepted _ ok _ _ _ _ _ _ => rw [eq] at ok; cases ok

end JsProof.Test262.TemporalZoneBag
