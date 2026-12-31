import ObjectTemporalBinaryDurationCapture
import ObjectTemporalRenderDuration

/-!
IsValidDuration takes ℝ(𝔽(x)) of each subsecond component before summing. Separate an invalid rounded total from a failure of our partial model.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.BinaryDuration
open Values (Number Text)
open Resolution (field Captured save Saved)
open DurationTime (sum Sum balance largest)

variable {b d e : Duration}

def smallHead (b : Duration) :=
  decide (b.years = 0 ∧ b.months = 0 ∧ b.weeks = 0 ∧ b.days = 0 ∧
    b.hours = 0 ∧ b.minutes = 0 ∧ b.seconds.natAbs < 2^53)

def rounded (b : Duration) : Option Duration := do
  guard (smallHead b)
  let milliseconds ← field b.milliseconds
  let microseconds ← field b.microseconds
  let nanoseconds ← field b.nanoseconds
  return {b with milliseconds,microseconds,nanoseconds}

structure Rounded (b d : Duration) : Prop where
  head : smallHead b = true
  ms : Captured b.milliseconds d.milliseconds
  us : Captured b.microseconds d.microseconds
  ns : Captured b.nanoseconds d.nanoseconds
  shape : d = {b with milliseconds := d.milliseconds, microseconds := d.microseconds, nanoseconds := d.nanoseconds}

theorem rounding (h : rounded b = some d) : Rounded b d := by
  unfold rounded at h
  obtain ⟨_,head,h⟩ := Exact.next h
  obtain ⟨_,m,h⟩ := Exact.next h
  obtain ⟨_,u,h⟩ := Exact.next h
  obtain ⟨_,n,h⟩ := Exact.next h
  cases h
  exact ⟨Resolution.guard_true head,Resolution.captured m,Resolution.captured u,
    Resolution.captured n,rfl⟩

theorem Rounded.unique (x : Rounded b d) (y : Rounded b e) : d = e := by
  calc
    d = _ := x.shape
    _ = _ := by rw [x.ms.unique y.ms,x.us.unique y.us,x.ns.unique y.ns]
    _ = e := y.shape.symm

theorem Rounded.seconds (h : Rounded b d) : d.seconds = b.seconds := by rw [h.shape]

theorem Rounded.total (h : Rounded b d) :
    d.normalized = b.seconds * nsPerSecond + d.milliseconds * 1000000 +
      d.microseconds * 1000 + d.nanoseconds := by
  have ok := h.head
  rw [smallHead,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,h₃,h₄,h₅,_⟩ := ok
  rw [h.shape,Duration.normalized]
  simp only [h₃,h₄,h₅,Int.zero_mul,Int.zero_add]

def inRange (d : Duration) := decide (d.normalized.natAbs < 1000000000 * 2^53)

/-- A rejected output must name an actual out-of-bounds rounded total.
    A failed conversion or an unsupported head cannot certify a throw. -/
def result (b : Duration) : Option (Option Duration) := do
  let d ← rounded b
  if inRange d then
    guard (save b = some d)
    return some d
  return none

inductive SlotResult (b : Duration) : Option Duration → Prop where
  | value {d : Duration} : Rounded b d → Saved b d → SlotResult b (some d)
  | range {d : Duration} : Rounded b d → 1000000000 * 2^53 ≤ d.normalized.natAbs → SlotResult b none

theorem checked {out} (h : result b = some out) : SlotResult b out := by
  unfold result at h
  obtain ⟨d,s,h⟩ := Exact.next h
  split at h
  · obtain ⟨_,ok,h⟩ := Exact.next h
    cases h
    simp only [guard] at ok
    split at ok
    · exact .value (rounding s) (Resolution.saved (by assumption))
    · cases ok
  · next no =>
    cases h
    exact .range (rounding s) (Nat.le_of_not_gt (fun lt => no (decide_eq_true lt)))

theorem disjoint (bad : SlotResult b none) (good : SlotResult b (some d)) : False := by
  cases bad with
  | range a h =>
    cases good with
    | value c s =>
      rw [a.unique c] at h
      exact Nat.not_lt_of_ge h (Duration.within s.output).2.2.2

end JsProof.Objects.Temporal.BinaryDuration
