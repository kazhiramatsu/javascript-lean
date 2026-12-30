import ObjectTemporalPrecisionStep
import ObjectTemporalDurationTime

/-!
Temporal Stage 4 round options. Read the Number before truncating
towards zero and checking the 1 to 10^9 interval. Instant uses the
length of a full day as its divisor. Wall time uses the next radix.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.StepRound
open Values (Number Text)
open Options (Measure Group)
open Rounding (Mode step step_pos)
open Precision (Settings)
open Assign (bind_some_iff)

/-- All supported instant units are strictly shorter than a day. The
step may equal a day. For local time the next higher unit is excluded,
except for the unique daily step. -/
def compatible (f : Family) (u : Measure) (base : Int) (n : Nat) : Bool :=
  match f with
  | .instant => !u.date && decide (nsPerDay % (base * n) = 0)
  | .time | .duration => !u.date && Precision.divides u n
  | .dateTime | .zonedDateTime =>
    if u = .day then n == 1 else !u.date && Precision.divides u n
  | _ => false

def mode : Option Text → Option Mode
  | none => some .halfExpand
  | some text => Rounding.readMode text

structure Fields where
  name : Text
  amount : Option Number
  rounding : Option Text

def read (f : Family) (a : Fields) : Option Settings := do
  let n ← Increment.read a.amount
  let m ← mode a.rounding
  let u ← Options.unitName a.name
  let k ← step u
  guard (compatible f u k n)
  return ⟨u,n,m⟩

structure Valid (f : Family) (a : Fields) (s : Settings) : Prop where
  truncated : Increment.Evaluates a.amount (some s.increment)
  range : 1 ≤ s.increment ∧ s.increment ≤ 1000000000
  rule : mode a.rounding = some s.mode
  unit : Options.unitName a.name = some s.unit
  scale : ∃ k, step s.unit = some k ∧ compatible f s.unit k s.increment = true ∧
    0 < k * s.increment

theorem valid {f a s} (ok : read f a = some s) : Valid f a s := by
  obtain ⟨n,inc,more⟩ := bind_some_iff.mp ok
  obtain ⟨m,how,more⟩ := bind_some_iff.mp more
  obtain ⟨u,name,more⟩ := bind_some_iff.mp more
  obtain ⟨k,length,more⟩ := bind_some_iff.mp more
  obtain ⟨_,fit,done⟩ := bind_some_iff.mp more
  cases done
  have range := Increment.within inc
  have allowed : compatible f u k n = true := by
    cases h : compatible f u k n with
    | true => rfl
    | false => rw [h] at fit; cases fit
  exact ⟨Increment.read_iff.mp inc,range,how,name,_,length,allowed,
    Precision.scaled (step_pos length) range.1⟩

end JsProof.Objects.Temporal.StepRound
