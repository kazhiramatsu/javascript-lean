import ObjectTemporalNudgeLimitCalendar

/-!
Check the first ComputeNudgeWindow for month rounding. For a positive
duration whose retained month count truncates to zero, the far count
is the increment itself. Both date durations are valid, yet adding the
far duration produces a well-formed date outside the ISO day limits.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.NudgeLimit
open Values (Number Text)
open Rounding (Civil Mode signed Difference)
open Options (Measure)
variable {a b t : Civil} {q k : Int} {f : Family} {x y : Payload}

def endDay (f : Family) (a : Civil) (q k : Int) :=
  (a.months (years f q * 12 + k)).date

def outside (f : Family) (a : Civil) (q k : Int) :=
  let d := endDay f a q k
  decide (1 < k ∧ k ≤ 1000000000 ∧ signed .trunc (months f q) k = 0) &&
    (record f q 0).valid && (record f q k).valid &&
    d.valid && decide (100000000 < d.epochDays) && !d.date

structure Beyond (f : Family) (a : Civil) (q k : Int) : Prop where
  increment : 1 < k ∧ k ≤ 1000000000
  start : Difference .trunc (months f q) k 0
  near : (record f q 0).valid = true
  far : (record f q (0 + k * 1)).valid = true
  endFields : (endDay f a q k).valid = true
  tooLate : 100000000 < (endDay f a q k).epochDays
  fails : (endDay f a q k).date = false

theorem beyond (h : outside f a q k = true) : Beyond f a q k := by
  simp only [outside,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨lo,hi,rounded⟩,near⟩,far⟩,fields⟩,epoch⟩,fail⟩ := h
  have pos : 0 < k := Int.lt_trans (by decide : (0 : Int) < 1) lo
  refine ⟨⟨lo,hi⟩,(Rounding.signed_iff pos).mp rounded,near,?_,fields,epoch,fail⟩
  rw [Int.mul_one,Int.zero_add]
  exact far

def check (f : Family) (x y : Payload) (k : Int) :=
  match Rounding.civil x,Rounding.civil y with
  | some a,some b =>
    (Exact.adjust a b).any fun t =>
      let q := Exact.candidate (Rounding.toward a b) a t
      aligned f a b t q && outside f a q k
  | _,_ => false

def Failed (f : Family) (x y : Payload) (k : Int) :=
  ∃ a b q, Rounding.civil x = some a ∧ Rounding.civil y = some b ∧
    Whole f a b q ∧ Beyond f a q k

theorem failed (ok : check f x y k = true) : Failed f x y k := by
  unfold check at ok
  split at ok
  · next a b left right =>
    cases middle : Exact.adjust a b with
    | none => rw [middle] at ok; cases ok
    | some t =>
      rw [middle] at ok
      obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨a,b,_,left,right,whole middle one,beyond two⟩
  · cases ok

end JsProof.Objects.Temporal.NudgeLimit
