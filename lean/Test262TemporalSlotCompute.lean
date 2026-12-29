import Test262TemporalSlotRelative

/-!
The callback computes real return values even in the cases where
the result is discarded. UTC operands use elapsed hours, year-months
use a count of months, and plain date times use calendar days.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSlot
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open TemporalTypes (Bag Part)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open TemporalInvalid (Op)

def largest : Family → Measure
  | .yearMonth => .year
  | .zonedDateTime => .hour
  | _ => .day

def delta (since : Bool) (a b : Payload) : Option Answer := do
  guard (ISO.Bounds.refOK a && ISO.Bounds.refOK b)
  let d ← Exact.compute since (largest a.family) a b
  return .instance (.duration d)

def compare (a b : Payload) : Option Answer := do
  let x ← ISO.Bounds.metric a
  let y ← ISO.Bounds.metric b
  return .sign (ISO.Bounds.signum (x-y))

/-- For Duration operations the last payload is the relative date.
Its kind is checked separately from the receiver and the durations. -/
def compute : TemporalInvalid.Op → List Payload → Option Answer
  | .fromString,[v] => some (.instance v)
  | .compare,[.duration x,.duration y,.date d] => order x y d
  | .round,[.duration x,.date d] => round x d
  | .total,[.duration x,.date d] => total x d
  | .compare,[x,y] => compare x y
  | .equals,[x,y] => some (.flag (decide (x = y)))
  | .until,[x,y] => delta false x y
  | .since,[x,y] => delta true x y
  | _,_ => none

inductive Computed : TemporalInvalid.Op → List Payload → Answer → Prop where
  | create : Computed .fromString [x] (.instance x)
  | duration : Relative d op vs answer →
      Computed op (vs.map Payload.duration ++ [.date d]) answer
  | compare : ISO.Bounds.metric a = some x → ISO.Bounds.metric b = some y →
      Computed .compare [a,b] (.sign (ISO.Bounds.signum (x-y)))
  | equal : (value = true ↔ a = b) → Computed .equals [a,b] (.flag value)
  | elapsed : ISO.Bounds.refOK a = true → ISO.Bounds.refOK b = true →
      Exact.Result since (largest a.family) a b d →
      Computed (if since then .since else .until) [a,b] (.instance (.duration d))

theorem elapsed {a b d since} (ok : delta since a b = some d) :
    Computed (if since then .since else .until) [a,b] d := by
  obtain ⟨_,h,ok⟩ := Exact.next ok
  obtain ⟨_,e,ok⟩ := Exact.next ok
  cases ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded h)
  exact .elapsed u v (Exact.computed e)

theorem compared {a b d} (ok : compare a b = some d) : Computed .compare [a,b] d := by
  obtain ⟨x,h,ok⟩ := Exact.next ok
  obtain ⟨y,g,ok⟩ := Exact.next ok
  cases ok
  exact .compare h g

theorem computed {op args d} (ok : compute op args = some d) : Computed op args d := by
  unfold compute at ok
  split at ok
  · cases ok
    exact .create
  · exact Computed.duration (ordered ok)
  · exact Computed.duration (rounded ok)
  · exact Computed.duration (totaled ok)
  · exact compared ok
  · cases ok
    exact .equal ⟨of_decide_eq_true,decide_eq_true⟩
  · exact elapsed ok
  · exact elapsed ok
  · cases ok

end JsProof.Test262.TemporalSlot
