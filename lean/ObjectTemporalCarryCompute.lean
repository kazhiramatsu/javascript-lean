import ObjectTemporalCarryClock

/-!
For a since call reverse the mode before selecting a boundary and
negate the duration after selection. The result materializes only
after unit balancing and a separate binary64 conversion of each slot.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Carry
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode Civil orient direction)
open Precision (Settings Fields)

/-- A calendar-month result carries into years. In the fixed branch
a calendar result may only use sub-day rounding with one integral
step dividing its radix. -/
def raw (since : Bool) (c : Config) (a b : Payload) : Option Duration := do
  let cfg := c.settings
  let m := direction since cfg.mode
  if cfg.unit = .month then
    guard (decide (c.large = .year))
    let x ← Rounding.civil a
    let y ← Rounding.civil b
    let n ← months m cfg.increment x y
    Rounding.display .yearsMonths (orient since n)
  else
    guard (decide (c.large ≠ .year ∨ cfg.unit.date = false))
    let n ← span m cfg.unit cfg.increment a b
    arrange since c.large a n

inductive Rebalanced (since : Bool) (c : Config) (a b : Payload) (d : Duration) : Prop where
  | months : c.settings.unit = .month → c.large = .year →
      Rounding.civil a = some x → Rounding.civil b = some y →
      Chosen (direction since c.settings.mode) c.settings.increment x y n →
      Rounding.Display .yearsMonths (orient since n) d → Rebalanced since c a b d
  | elapsed : c.settings.unit ≠ .month → (c.large ≠ .year ∨ c.settings.unit.date = false) →
      Rounded (direction since c.settings.mode) c.settings.unit c.settings.increment a b n →
      Arranged since c.large a n d → Rebalanced since c a b d

theorem rebalanced {since} {c : Config} {a b d} (positive : 0 < c.settings.increment)
    (ok : raw since c a b = some d) : Rebalanced since c a b d := by
  unfold raw at ok
  dsimp only at ok
  split at ok
  · next m =>
    obtain ⟨_,unit,ok⟩ := Exact.next ok
    obtain ⟨x,h,ok⟩ := Exact.next ok
    obtain ⟨y,g,ok⟩ := Exact.next ok
    obtain ⟨n,span,ok⟩ := Exact.next ok
    exact .months m (of_decide_eq_true (Resolution.guard_true unit)) h g
      (chosen span) (Rounding.displayed ok)
  · next n =>
    obtain ⟨_,unit,ok⟩ := Exact.next ok
    obtain ⟨k,span,ok⟩ := Exact.next ok
    exact .elapsed n (of_decide_eq_true (Resolution.guard_true unit)) (rounded positive span)
      (arranged ok)

def compute (since : Bool) (p : Params) (a b : Payload) : Option Duration := do
  guard (decide (a.family = b.family) && ISO.Bounds.refOK a && ISO.Bounds.refOK b)
  let cfg ← p.read a.family
  let d ← raw since cfg a b
  Resolution.save d

structure Difference (since : Bool) (p : Params) (a b : Payload) (result : Duration) : Prop where
  family : a.family = b.family
  firstDays : ISO.Bounds.refOK a = true ∧ ISO.Bounds.refOK b = true
  rounded : ∃ cfg d, Valid p a.family cfg ∧ Rebalanced since cfg a b d ∧ Resolution.Saved d result
  valid : result.valid = true

theorem computed {since p a b result} (ok : compute since p a b = some result) :
    Difference since p a b result := by
  unfold compute at ok
  obtain ⟨_,g,ok⟩ := Exact.next ok
  obtain ⟨cfg,inputs,ok⟩ := Exact.next ok
  obtain ⟨d,calcFields,ok⟩ := Exact.next ok
  have pass := Resolution.guard_true g
  simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
  have v := parsed inputs
  have saved := Resolution.saved ok
  exact ⟨pass.1.1,⟨pass.1.2,pass.2⟩,⟨_,_,v,rebalanced v.inputs.lower calcFields,saved⟩,
    saved.output⟩

end JsProof.Objects.Temporal.Carry
