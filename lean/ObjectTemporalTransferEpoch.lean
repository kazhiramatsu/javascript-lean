import ObjectTemporalZoneClock
import ObjectTemporalEpochKernel
import ObjectTemporalRenderISO

/-!
Fixed-offset conversions and explicit-zone formatting. The constructor
accepts only an identifier. The other methods parse a time-zone string.
A civil input determines a local clock. An instant or existing zoned
input instead fixes the UTC coordinate.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Transfer
open Values (Number Text)
open ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)

inductive Method where
  | construct (n : Int)
  | instant | date | dateTime | replace | format
  deriving DecidableEq, Lean.ToExpr

def Method.owner : Method → Family
  | .construct _ | .replace => .zonedDateTime
  | .instant | .format => .instant
  | .date => .date
  | .dateTime => .dateTime

def Method.name : Method → String
  | .construct _ => "ZonedDateTime"
  | .replace => "withTimeZone"
  | .instant => "toZonedDateTimeISO"
  | .date | .dateTime => "toZonedDateTime"
  | .format => "toString"

def Method.constructor : Method → Bool
  | .construct _ => true
  | _ => false

def classify (m : Method) (x : Text) : Option Verdict :=
  if m.constructor then ZoneString.identifier x else ZoneString.parse x

theorem bounded {m x z} (ok : classify m x = some (.valid z)) : ZoneString.bounded z := by
  unfold classify at ok
  split at ok
  · exact ZoneString.valid_identifier ok
  · exact ZoneString.accepted ok

def ready : Method → Option Payload → Bool
  | .construct n,none => validInstant n
  | .construct _,some _ | _,none => false
  | m,some v => decide (v.family = m.owner) && v.valid

def epoch : Method → Option Payload → Zone → Option Int
  | .construct n,none,_ => some n
  | .instant,some (.instant n),_ | .replace,some (.zonedUTC n),_ => some n
  | .date,some (.date d),z => some (d.utc {} - zoneNS z)
  | .dateTime,some (.dateTime d t),z => some (d.utc t - zoneNS z)
  | _,_,_ => none

inductive Coordinate (z : Zone) : Method → Option Payload → Int → Prop
  | construct : Coordinate z (.construct n) none n
  | instant : Coordinate z .instant (some (.instant n)) n
  | replace : Coordinate z .replace (some (.zonedUTC n)) n
  | date : n + zoneNS z = d.utc {} → Coordinate z .date (some (.date d)) n
  | dateTime : n + zoneNS z = d.utc t → Coordinate z .dateTime (some (.dateTime d t)) n

theorem coordinate {m v z n} (ok : epoch m v z = some n) : Coordinate z m v n := by
  unfold epoch at ok
  split at ok
  · cases ok; exact .construct
  · cases ok; exact .instant
  · cases ok; exact .replace
  · cases ok; exact .date (Int.sub_add_cancel _ _)
  · cases ok; exact .dateTime (Int.sub_add_cancel _ _)
  · cases ok

-- ToString with an explicit UTC option uses +00:00. Its suffix is
-- different from the UTC identifier and from the implicit Z spelling.
def suffix (z : Zone) := label (some (ZoneString.minutes z))

def six (s : Text) : Text := s.drop (s.length - 6)

theorem last_six (s : Text) (z : Zone) : six (s ++ suffix z) = suffix z := by
  have size : (suffix z).length = 6 := rfl
  rw [six,List.length_append,size,Nat.add_sub_cancel,List.drop_left]

def format (v : Option Payload) (z : Zone) : Option Text := do
  let some (.instant n) := v | none
  let c ← Epoch.wall n (zoneNS z)
  return Render.combined .auto c ++ suffix z

theorem formatted {v z s} (ok : format v z = some s) :
    (∃ n c, v = some (.instant n) ∧ Epoch.Local n (zoneNS z) c ∧
      s = Render.combined .auto c ++ suffix z) ∧ six s = suffix z := by
  unfold format at ok
  split at ok
  · rename_i n
    cases h : Epoch.wall n (zoneNS z) with
    | none => rw [h] at ok; cases ok
    | some c =>
      rw [h] at ok
      cases ok
      exact ⟨⟨n,c,rfl,Epoch.local_time h,rfl⟩,last_six _ _⟩
  · cases ok

end JsProof.Objects.Temporal.Transfer
