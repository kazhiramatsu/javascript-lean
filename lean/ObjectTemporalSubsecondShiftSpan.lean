import ObjectTemporalResolutionSlots
import ObjectTemporalDurationApply

/-!
Exact single-unit duration-like inputs. The Number binding, Duration.from, the branded argument copy and the optional negation all preserve the integer count.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.SubsecondShift
open Values (Number Text)
open Rounding (orient Balanced balanced utc utc_exact checkedClock Civil)
open Resolution (Captured Saved field save)


inductive Scale where
  | sec | milli | micro | nano
  deriving Repr, Lean.ToExpr

def Scale.width : Scale → Int
  | .sec => 1000000000
  | .milli => 1000000
  | .micro => 1000
  | .nano => 1

def Scale.put (n : Int) : Scale → Duration
  | .sec => {seconds := n}
  | .milli => {milliseconds := n}
  | .micro => {microseconds := n}
  | .nano => {nanoseconds := n}

theorem Scale.total (k : Scale) (n : Int) : (k.put n).normalized = n * k.width := by
  cases k <;> simp [put,width,Duration.normalized,nsPerSecond]

theorem Scale.timeOnly (k : Scale) (n : Int) :
    DurationTime.fixed (k.put n) = true ∧ (k.put n).days = 0 := by
  cases k <;> exact ⟨rfl,rfl⟩

def maximum : Int := 2^53 - 1

inductive Amount where
  | safe (negative : Bool)
  | localValue (negative : Bool)
  deriving Repr, Lean.ToExpr

def Amount.coefficient (big : Nat) : Amount → Int
  | .safe neg => orient neg maximum
  | .localValue neg => orient neg big

structure Term where
  scale : Scale
  amount : Amount
  deriving Repr, Lean.ToExpr

def Term.number (a : Term) (big : Nat) := a.amount.coefficient big
def Term.raw (a : Term) (big : Nat) : Duration := a.scale.put (a.number big)
def Term.signed (a : Term) (big : Nat) (sub : Bool) : Duration :=
  a.scale.put (orient sub (a.number big))

/-- Both Number constants and the larger local binding must be exact.
    The latter may exceed the contiguous binary64 integer range. -/
def supports (a : Term) (big : Nat) (sub : Bool) : Bool :=
  let n := a.number big
  decide (field n = some n ∧ save (a.raw big) = some (a.raw big) ∧
    save (a.signed big sub) = some (a.signed big sub))

structure Span (a : Term) (big : Nat) (sub : Bool) : Prop where
  number : Captured (a.number big) (a.number big)
  argument : Saved (a.raw big) (a.raw big)
  signed : Saved (a.signed big sub) (a.signed big sub)
  count : (a.signed big sub).normalized = orient sub (a.number big) * a.scale.width
  units : DurationTime.fixed (a.signed big sub) = true ∧ (a.signed big sub).days = 0

theorem span {a big sub} (ok : supports a big sub = true) : Span a big sub := by
  unfold supports at ok
  obtain ⟨n,raw,signed⟩ := of_decide_eq_true ok
  exact ⟨Resolution.captured n,Resolution.saved raw,Resolution.saved signed,
    a.scale.total _,a.scale.timeOnly _⟩

theorem Span.bounded {a big sub} (h : Span a big sub) :
    (orient sub (a.number big) * a.scale.width).natAbs < 1000000000 * 2^53 := by
  rw [← h.count]
  exact (Duration.within h.signed.output).2.2.2

end JsProof.Objects.Temporal.SubsecondShift
