import ObjectTemporalRegion

/-!
The region's offset is a host function of the identifier and instant.
The function may have discontinuities and historical second precision.
The civil result certifies the exact UTC round trip. No time zone
transition table or constant offset is assumed for a city.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Region
open Values (Text)

open ZoneString (Zone)

structure Offset where
  nanos : Int
  small : nanos.natAbs < nsPerDay.toNat

structure Local (now : Now.Reading) (off : Offset) where
  date : Date
  time : Time
  validDate : date.date = true
  validTime : time.valid = true
  validPair : date.dateTime time = true
  roundTrip : date.utc time = now.ns + off.nanos

structure Clock where
  db : Host
  fixed : ZoneString.Clock
  now : Nat → Now.Reading
  offset : Text → Int → Offset
  civil : ∀ id i, Local (now i) (offset id (now i).ns)

def payload (h : Clock) (name : Text) (i : Nat) : Now.Kind → Payload
  | .instant => .instant (h.now i).ns
  | .zonedDateTime => .zonedUTC (h.now i).ns
  | .plainDate => .date (h.civil name i).date
  | .plainTime => .time (h.civil name i).time
  | .plainDateTime => .dateTime (h.civil name i).date (h.civil name i).time

theorem facts (h : Clock) (name : Text) (i : Nat) (k : Now.Kind) :
    (payload h name i k).family = k.family ∧ (payload h name i k).valid = true := by
  cases k with
  | instant | zonedDateTime => exact ⟨rfl,(h.now i).legal⟩
  | plainDate => exact ⟨rfl,(h.civil name i).validDate⟩
  | plainTime => exact ⟨rfl,(h.civil name i).validTime⟩
  | plainDateTime => exact ⟨rfl,(h.civil name i).validPair⟩

theorem local_exact (h : Clock) (name : Text) (i : Nat) :
    let c := h.civil name i
    c.date.utc c.time = (h.now i).ns + (h.offset name (h.now i).ns).nanos :=
  (h.civil name i).roundTrip

theorem zoned_independent (h : Clock) (x y : Text) (i : Nat) :
    payload h x i .zonedDateTime = payload h y i .zonedDateTime := rfl

/-- An abstract witness for the interface only. It contains no historical data. -/
def exampleClock : Clock where
  db := covered
  fixed := ZoneString.exampleClock
  now _ := Now.epoch.toReading
  offset _ _ := ⟨0,by decide⟩
  civil _ _ := ⟨Now.epoch.date,Now.epoch.time,Now.epoch.validDate,Now.epoch.validTime,
    Now.epoch.validPair,by rw [Now.epoch.exactUTC];rfl⟩

end JsProof.Objects.Temporal.Region
