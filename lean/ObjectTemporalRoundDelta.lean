import ObjectTemporalRoundWindow

/-!
Compute a signed difference in the direction of the method call.
For since the internal rounding mode is reversed and the resulting
quantity is negated once. Hours, days and weeks are exact on the UTC
axis. Year and month endpoints are determined by the ISO calendar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Temporal.Rounding
open Values (Text)
open Options (Measure Field ascii)

def coordinate : Payload → Option Int
  | .time t => some t.ns
  | .yearMonth d => some (({d with day := 1} : Date).utc {})
  | p => ISO.Bounds.metric p

def scale : Measure → Option Int
  | .week => some (7 * nsPerDay)
  | u => step u

theorem positive {u n} (h : scale u = some n) : 0 < n := by
  cases u <;> cases h <;> decide

def span : Measure → Option Int
  | .year => some 12
  | .month => some 1
  | _ => none

def quantify (m : Mode) (u : Measure) (a b : Payload) : Option Int :=
  match span u with
  | some width => do
    let start ← civil a
    let dest ← civil b
    calendar m start dest width
  | none => do
    let k ← scale u
    let x ← coordinate a
    let y ← coordinate b
    return signed m (y-x) k

inductive Quantity (m : Mode) (u : Measure) (a b : Payload) (n : Int) : Prop where
  | constant {k x y} : span u = none → scale u = some k →
      coordinate a = some x → coordinate b = some y →
      Difference m (y-x) k n → Quantity m u a b n
  | irregular {width x y} : span u = some width → civil a = some x → civil b = some y →
      Relative m x y width n → Quantity m u a b n

variable {a b : Payload} {x y n k : Int} {u : Measure} {m : Mode} {since : Bool}

theorem quantified (ok : quantify m u a b = some n) : Quantity m u a b n := by
  unfold quantify at ok
  cases sp : span u with
  | some width =>
    rw [sp] at ok
    cases ax : civil a <;> rw [ax] at ok
    · cases ok
    dsimp only [bind,Option.bind] at ok
    cases by' : civil b <;> rw [by'] at ok
    · cases ok
    exact .irregular sp ax by' (relative ok)
  | none =>
    rw [sp] at ok
    cases sz : scale u <;> rw [sz] at ok
    · cases ok
    dsimp only [bind,Option.bind] at ok
    cases ax : coordinate a <;> rw [ax] at ok
    · cases ok
    dsimp only at ok
    cases by' : coordinate b <;> rw [by'] at ok
    · cases ok
    cases ok
    exact .constant sp sz ax by' ((signed_iff (positive sz)).mp rfl)

def direction (since : Bool) (m : Mode) := if since then m.reverse else m

def quantity (since : Bool) (m : Mode) (u : Measure) (a b : Payload) : Option Int :=
  (quantify (direction since m) u a b).map (orient since)

theorem amount (ok : quantity since m u a b = some n) :
    ∃ q, Quantity (direction since m) u a b q ∧ n = orient since q := by
  unfold quantity at ok
  cases hit : quantify (direction since m) u a b <;> rw [hit] at ok <;> cases ok
  exact ⟨_,quantified hit,rfl⟩

theorem since_exact (sz : scale u = some k) (fixed : span u = none)
    (ax : coordinate a = some x) (by' : coordinate b = some y) :
    quantity true m u a b = some (signed m (x-y) k) := by
  unfold quantity quantify
  rw [fixed,sz,ax,by']
  change some (-signed m.reverse (y-x) k) = _
  rw [← Int.neg_sub,reverse_difference m _ (positive sz)]

end JsProof.Objects.Temporal.Rounding
