import ObjectTemporalDurationParse
import NumberOverflow

/-!
A necessary condition for TemporalDurationString. Distinguish the
date and time units, count every digit before Number conversion, and
retain the presence of a decimal point even if its value is zero.
A fractional hour or minute must terminate the entire duration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.RejectText
open Values (Number Text)
open Values.Binary64 (overflowThreshold)
open DurationLiteral (Column unit)

def upper (u : Nat) := if 97 ≤ u ∧ u ≤ 122 then u - 32 else u

/-- No limit on the number of digits. In particular an arbitrary
number of leading zeroes does not cause an overflow. -/
def digits (acc : Nat) : Text → Nat × Text
  | [] => (acc,[])
  | u::us =>
    if ISO.decimal u then digits (10 * acc + (u - 48)) us else (acc,u::us)

def coefficient : Text → Option (Nat × Text)
  | [] => none
  | u::us => if ISO.decimal u then some (digits (u-48) us) else none

def head (p : Nat) : Text → Bool × Text
  | [] => (decide (4 < p),[])
  | u::us =>
    if 4 < p then (true,u::us)
    else if upper u = 84 then (true,us)
    else (false,u::us)

def scan (prev : Nat) (xs : Text) : Option (Column × Text) := do
  let (time,t) := head prev xs
  let (n,t) ← coefficient t
  guard (n < overflowThreshold)
  let fractional := match t with | 44::_ | 46::_ => true | _ => false
  let (_,u::us) ← ISO.fraction t | none
  let k ← unit time (upper u)
  guard (!fractional || (time && us.isEmpty))
  return (k,us)

def step (p : Nat) (xs : Text) : Option (Column × Text) :=
  match scan p xs with
  | some (k,t) => if p < k.order then some (k,t) else none
  | none => none

def start : Text → Option Text
  | 45::c::t | 43::c::t => if upper c = 80 then some t else none
  | c::t => if upper c = 80 then some t else none
  | [] => none

inductive Sequence : Nat → Text → Prop where
  | endUnit {prev xs k} : step prev xs = some (k,[]) → Sequence prev xs
  | more {prev xs k c t} : step prev xs = some (k,c::t) →
      Sequence k.order (c::t) → Sequence prev xs

def consume : Nat → Nat → Text → Bool
  | 0,_,_ => false
  | fuel+1,p,xs =>
    match step p xs with
    | none => false
    | some (_,[]) => true
    | some (k,c::t) => consume fuel k.order (c::t)

def duration (x : Text) := (start x).any (consume 7 0)

theorem increasing {p xs k t} (hit : step p xs = some (k,t)) :
    p < k.order ∧ k.order ≤ 7 := by
  unfold step at hit
  split at hit
  · split at hit
    · next lt =>
      cases hit
      exact ⟨lt,by cases k <;> decide⟩
    · cases hit
  · cases hit

theorem complete {p src} (h : Sequence p src) (fuel : Nat) (enough : 7 ≤ p+fuel) :
    consume fuel p src = true := by
  induction h generalizing fuel with
  | endUnit hit =>
    obtain ⟨lt,le⟩ := increasing hit
    cases fuel with
    | zero => exact False.elim (Nat.not_le.mpr lt (Nat.le_trans le enough))
    | succ n => rw [consume,hit]
  | more hit _ ih =>
    obtain ⟨lt,le⟩ := increasing hit
    cases fuel with
    | zero => exact False.elim (Nat.not_le.mpr lt (Nat.le_trans le enough))
    | succ n =>
      rw [consume,hit]
      rw [Nat.add_succ,← Nat.succ_add] at enough
      exact ih _ (Nat.le_trans enough (Nat.add_le_add_right lt n))

theorem sound {p src fuel} (h : consume fuel p src = true) : Sequence p src := by
  induction fuel generalizing p src with
  | zero => cases h
  | succ n ih =>
    rw [consume] at h
    split at h
    · cases h
    · next hit => exact .endUnit hit
    · next hit => exact .more hit (ih h)

theorem duration_iff (x : Text) : duration x = true ↔ ∃ t, start x = some t ∧ Sequence 0 t := by
  constructor
  · intro ok
    rw [duration] at ok
    cases hit : start x with
    | none => rw [hit] at ok; cases ok
    | some t =>
      rw [hit] at ok
      exact ⟨t,rfl,sound (fuel := 7) ok⟩
  · rintro ⟨t,hit,seq⟩
    rw [duration,hit]
    exact complete seq 7 (by decide)

end JsProof.Objects.Temporal.RejectText
