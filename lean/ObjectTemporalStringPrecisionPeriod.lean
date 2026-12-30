import ObjectTemporalRenderResult

/-!
TemporalDurationToString groups only the subsecond fields into the
seconds component. The default and nanosecond forms skip rebalancing.
For coarser precision, round the time component alone, then carry to
the largest original unit or to seconds, whichever is larger.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.StringPrecision
open Values (Number Text)
open Objects.Temporal.Options (Measure Field ascii)
open Objects.Temporal.Rounding (Mode)
open Render (Precision decimal)

def component (x : Int) (unit : Nat) : Text :=
  if x = 0 then [] else decimal x.natAbs ++ [unit]

def secondsNS (d : Duration) :=
  d.seconds * nsPerSecond + d.milliseconds * 1000000 + d.microseconds * 1000 + d.nanoseconds

def prefixDate (d : Duration) :=
  component d.years 89 ++ component d.months 77 ++ component d.weeks 87 ++ component d.days 68

def prefixTime (d : Duration) := component d.hours 72 ++ component d.minutes 77

def secondsText (p : Render.Precision) (n : Nat) : Text :=
  decimal (n / 1000000000) ++ Render.fraction p (n % 1000000000) ++ [83]

def period (p : Render.Precision) (d : Duration) : Text :=
  let date := prefixDate d
  let clock := prefixTime d
  let n := (secondsNS d).natAbs
  let tail := if n = 0 ∧ p = .auto ∧ (date ++ clock).isEmpty = false
    then [] else secondsText p n
  let sign := if d.fields.any (fun x => decide (x < 0)) then [45] else []
  let time := clock ++ tail
  sign ++ [80] ++ date ++ if time.isEmpty then [] else 84 :: time

def carry (d : Duration) (delta : Int) : Duration :=
  if d.years ≠ 0 ∨ d.months ≠ 0 ∨ d.weeks ≠ 0 ∨ d.days ≠ 0 then
    let c := ISO.Bounds.decompose .day delta
    {c with years := d.years,months := d.months,weeks := d.weeks,days := d.days+c.days}
  else if d.hours ≠ 0 then ISO.Bounds.decompose .hour delta
  else if d.minutes ≠ 0 then Render.rebalance true delta
  else ISO.Bounds.decompose .second delta

def clock (d : Duration) := d.normalized - d.days * nsPerDay

def rounded (m : Mode) (d : Duration) (k : Int) : Option Duration :=
  let n := Rounding.signed m (clock d) k
  let r := carry d n
  if r.valid ∧ r.normalized = d.days * nsPerDay + n then some r else none

def displayDuration (p : Render.Precision) (m : Mode) (d : Duration) : Option Text :=
  match p with
  | .minute => none
  | .auto | .nano => some (period p d)
  | _ => (Rounding.step p.measure).bind (fun k => (rounded m d k).map (period p))

structure Balanced (m : Mode) (d : Duration) (k : Int) (r : Duration) : Prop where
  exact : ∃ n, Rounding.Difference m (clock d) k n ∧ r = carry d n ∧
    r.normalized = d.days * nsPerDay + n
  valid : r.valid = true

theorem balanced {m d k r} (pos : 0 < k) (ok : rounded m d k = some r) : Balanced m d k r := by
  unfold rounded at ok
  dsimp only at ok
  split at ok
  · rename_i good
    cases ok
    exact ⟨⟨_,(Rounding.signed_iff pos).mp rfl,rfl,good.2⟩,good.1⟩
  · cases ok

theorem automatic (m : Mode) (d : Duration) :
    displayDuration .auto m d = some (period .auto d) := rfl

theorem preserved_ns (n : Nat) :
    n / 1000000000 * 1000000000 + n % 1000000000 = n := Nat.div_add_mod' _ _

end JsProof.Objects.Temporal.StringPrecision
