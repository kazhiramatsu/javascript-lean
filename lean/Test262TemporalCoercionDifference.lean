import Test262TemporalCoercionSample

/-!
For ISO year-months the default largest unit is year. Extract whole
years before truncating the residual months. Restrict both first-of-month
references and their rounding candidates to the interior of the ISO range.
The fixed time and day paths reuse the general increment derivation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open TemporalUnitOrder (Actors Both Install left right)
open GeneratorMeta (V key ascii)
open TemporalTypes (Fault TypeErrorInfo)
open Objects.Temporal.NumberHook (Log Hook)
open Precision (Settings Fields)

variable {S : Type} {r : Realm} {s : Site} {w u v t z : World S} {fn i j : ObjectId}
  {a b : Point} {err : TypeErrorInfo} {strict since : Bool}

open Objects.Temporal.Rounding (orient signed display)

abbrev monthPair (x y : Int) := x.natAbs < 2400000 ∧ y.natAbs < 2400000

def safeRange (x y : Int) : Bool := decide (x.natAbs < 2400000 ∧ y.natAbs < 2400000)

def monthBalance (since : Bool) (x y : Int) (step : Nat) : Int :=
  let diff := y-x
  orient since (diff.tdiv 12 * 12 + signed .trunc (diff.tmod 12) step)

def calculate (since : Bool) (config : Settings) (a b : Payload) : Option Duration := do
  if a.family = .yearMonth then
    guard (b.family = .yearMonth ∧ config.mode = .trunc ∧ config.unit = .month ∧
      0 < config.increment ∧ config.increment ≤ 12)
    guard (ISO.Bounds.refOK a && ISO.Bounds.refOK b)
    let x ← Exact.coordinate a
    let y ← Exact.coordinate b
    guard (safeRange x y)
    let out ← display .yearsMonths (monthBalance since x y config.increment)
    return out
  Precision.compute since config a b

inductive Balanced (since : Bool) (config : Settings) (a b : Payload) (d : Duration) : Prop where
  | month {x y m} : a.family = .yearMonth → b.family = .yearMonth →
      config.mode = .trunc → config.unit = .month → 0 < config.increment →
      config.increment ≤ 12 → ISO.Bounds.refOK a = true → ISO.Bounds.refOK b = true →
      Exact.coordinate a = some x → Exact.coordinate b = some y → monthPair x y →
      Rounding.Difference .trunc ((y-x).tmod 12) (config.increment : Int) m →
      Rounding.Display .yearsMonths (orient since ((y-x).tdiv 12 * 12 + m)) d →
      Balanced since config a b d
  | fixed : a.family ≠ .yearMonth → a.family = b.family →
      Precision.Derivation since config a b d → Balanced since config a b d

theorem Balanced.valid {since cfg a b d} (h : Balanced since cfg a b d) : d.valid = true := by
  cases h with
  | month _ _ _ _ _ _ _ _ _ _ _ _ r => exact r.valid
  | fixed _ _ h => exact h.valid

private theorem acceptedGuard {p : Prop} [Decidable p] {x : Unit}
    (h : (guard p : Option Unit) = some x) : p := by
  unfold guard at h
  split at h
  · assumption
  · cases h

theorem calculated {since} {cfg : Settings} {a b d} (low : 1 ≤ cfg.increment)
    (ok : calculate since cfg a b = some d) : Balanced since cfg a b d := by
  unfold calculate at ok
  split at ok
  · next yr =>
    obtain ⟨_,g,ok⟩ := Exact.next ok
    obtain ⟨_,h,ok⟩ := Exact.next ok
    obtain ⟨x,fx,ok⟩ := Exact.next ok
    obtain ⟨y,fy,ok⟩ := Exact.next ok
    obtain ⟨_,lim,ok⟩ := Exact.next ok
    obtain ⟨family,mode,unit,pos,hi⟩ := acceptedGuard g
    obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp (Resolution.guard_true h)
    exact .month yr family mode unit pos hi le ri fx fy
      (of_decide_eq_true (Resolution.guard_true lim))
      ((Rounding.signed_iff (Int.ofNat_lt.mpr pos)).mp rfl) (Rounding.displayed ok)
  · next other =>
    have pair := Precision.computed low ok
    exact .fixed other pair.1 pair.2

end JsProof.Test262.TemporalCoercion
