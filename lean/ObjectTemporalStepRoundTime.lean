import ObjectTemporalStepRoundWidth

/-!
RoundTime operates inside a unit-specific window. Its quotient
selects the retained higher fields. For an Instant the entire signed
BigInt participates in the decision, with the unsigned mode for a
positive direction even before the epoch.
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

open Rounding (localNs window Interval Difference signed positive_window)

structure Local (s : Settings) (k x y : Int) : Prop where
  day : 0 ≤ x ∧ x < nsPerDay
  decision : ∃ q n, Interval x (window s.unit) q ∧
    Difference s.mode (x - q * window s.unit) k n ∧ y = q * window s.unit + n

def wall (s : Settings) (k x : Int) : Option Int :=
  if 0 ≤ x ∧ x < nsPerDay then some (localNs s.mode s.unit k x) else none

theorem local_result {s : Settings} {k x y : Int} (pos : 0 < k) (ok : wall s k x = some y) :
    Local s k x y := by
  have range : 0 ≤ x ∧ x < nsPerDay := by
    unfold wall at ok
    split at ok
    · assumption
    · cases ok
  rw [wall,ite_eq_left range] at ok
  cases ok
  have iv := Rounding.interval x (positive_window s.unit)
  have rest : x - x % window s.unit = x / window s.unit * window s.unit := by
    rw [← iv.gaps.1,Int.sub_sub_self]
  refine ⟨range,_,signed s.mode (x % window s.unit) k,iv,?_,?_⟩
  · rw [iv.gaps.1]
    exact (Rounding.signed_iff pos).mp rfl
  · exact congrArg (· + _) rest

/-- On a fixed offset the same offset is used in both directions.
For durations this fragment keeps a day or hour as the largest unit. -/
def compute (s : Settings) (offset k : Int) : Payload → Option Payload
  | .instant n => some (.instant (Rounding.instant s.mode n k))
  | .zonedUTC n => do
    let x := (n + offset) % nsPerDay
    return .zonedUTC (n - x + (← wall s k x))
  | .time t => do
    let ns ← wall s k t.ns
    return .time (← Rounding.checkedClock ns)
  | .dateTime d t => do
    let ns ← wall s k t.ns
    return .dateTime (← Rounding.advance d ns) (← Rounding.checkedClock ns)
  | .duration d => do
    guard (DurationTime.fixed d && decide (DurationTime.largest d ≤ 1))
    return .duration (DurationTime.balance (DurationTime.largest d) (signed s.mode d.normalized k))
  | _ => none

inductive Rounded (s : Settings) (offset k : Int) : Payload → Payload → Prop where
  | instant {x y : Int} :
      Rounding.Chosen (s.mode.unsigned false) x k y →
      Rounded s offset k (.instant x) (.instant y)
  | zone {n x y : Int} :
      x = (n+offset) % nsPerDay → Local s k x y →
      Rounded s offset k (.zonedUTC n) (.zonedUTC (n-x+y))
  | time {x t : Time} {ns : Int} :
      Local s k x.ns ns → Rounding.Balanced ns t →
      Rounded s offset k (.time x) (.time t)
  | dateTime {d e : Date} {x t : Time} {ns : Int} :
      Local s k x.ns ns → Rounding.advance d ns = some e → Rounding.Balanced ns t →
      Rounded s offset k (.dateTime d x) (.dateTime e t)
  | duration {a b : Duration} :
      DurationTime.fixed a = true → DurationTime.largest a ≤ 1 →
      Difference s.mode a.normalized k b.normalized →
      b = DurationTime.balance (DurationTime.largest a) b.normalized →
      Rounded s offset k (.duration a) (.duration b)

end JsProof.Objects.Temporal.StepRound
