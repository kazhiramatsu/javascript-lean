import ObjectTemporalResolutionSlots
import ObjectTemporalDurationApply

/-!
Read large Duration coefficients using the exact finite units of a JavaScript Number. Verify the second conversion performed by CreateTemporalDuration as well.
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

structure Bag where
  seconds : Option Int
  milliseconds : Int
  microseconds : Int
  deriving Repr, Lean.ToExpr

def Bag.source (a : Bag) : Duration :=
  { seconds := a.seconds.getD 0, milliseconds := a.milliseconds, microseconds := a.microseconds }

/-- Decimal coefficients on the left of Number conversion. The first validity
    test is on their binary64 values, never on the decimal coefficients. -/
def convert (a : Bag) : Option Duration := do
  let microseconds ← field a.microseconds
  let milliseconds ← field a.milliseconds
  let seconds ← field (a.seconds.getD 0)
  let x : Duration := {seconds,milliseconds,microseconds}
  guard (save x = some x)
  return x

structure Converted (a : Bag) (d : Duration) : Prop where
  microseconds : Captured a.microseconds d.microseconds
  milliseconds : Captured a.milliseconds d.milliseconds
  seconds : Captured (a.seconds.getD 0) d.seconds
  others : d = {seconds := d.seconds, milliseconds := d.milliseconds, microseconds := d.microseconds}
  slots : Saved d d

variable {a : Bag} {d e : Duration}

theorem converted (h : convert a = some d) : Converted a d := by
  unfold convert at h
  obtain ⟨u,hu,h⟩ := Exact.next h
  obtain ⟨m,hm,h⟩ := Exact.next h
  obtain ⟨s,hs,h⟩ := Exact.next h
  obtain ⟨_,ok,h⟩ := Exact.next h
  cases h
  simp only [guard] at ok
  split at ok
  · exact ⟨Resolution.captured hu,Resolution.captured hm,Resolution.captured hs,
      rfl,Resolution.saved (by assumption)⟩
  · cases ok

theorem Converted.unique (x : Converted a d) (y : Converted a e) : d = e := by
  calc
    d = _ := x.others
    _ = _ := by rw [x.seconds.unique y.seconds,x.milliseconds.unique y.milliseconds,
      x.microseconds.unique y.microseconds]
    _ = e := y.others.symm

end JsProof.Objects.Temporal.BinaryDuration
