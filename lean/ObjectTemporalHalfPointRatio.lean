import ObjectTemporalSpanSeriesResult
import ObjectTemporalRoundDuration

/-!
Evaluate a positive total from a reference at midnight in ISO or UTC.
For irregular units take the actual adjacent calendar endpoints. Equal
strictly positive gaps witness a tie without division or floating point.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.HalfPoint
open Values (Number Text)
open Rounding (Civil Mode)
open Options (Measure)
variable {u : Measure} {q : Nat} {a b : Civil} {v w : Payload} {d : Duration}

def fixed (u : Measure) (a b : Civil) (q : Nat) :=
  match Rounding.scale u with
  | some n => decide (2 * (b.epoch - a.epoch) = (2 * (q : Int) + 1) * n)
  | none => false

def calendar (width : Int) (a b : Civil) (q : Nat) :=
  Rounding.enclosed a b width false q &&
  decide (Rounding.gap false (Rounding.edge a width false q) b =
    Rounding.gap false b (Rounding.edge a width false (q+1)))

def half (u : Measure) (a b : Civil) (q : Nat) :=
  match Rounding.span u with
  | some width => calendar width a b q
  | none => fixed u a b q

inductive Half (u : Measure) (a b : Civil) (q : Nat) : Prop where
  | fixed : Rounding.span u = none → Rounding.scale u = some n → 0 < n →
       2 * (b.epoch - a.epoch) = (2 * (q : Int) + 1) * n → Half u a b q
  | calendar : Rounding.span u = some width → Rounding.Window a b width false q →
       0 < Rounding.gap false (Rounding.edge a width false q) b →
       Rounding.gap false (Rounding.edge a width false q) b =
         Rounding.gap false b (Rounding.edge a width false (q+1)) → Half u a b q

theorem midpoint (h : half u a b q = true) : Half u a b q := by
  unfold half at h
  cases span : Rounding.span u <;> rw [span] at h
  · change fixed u a b q = true at h
    unfold fixed at h
    cases scale : Rounding.scale u <;> rw [scale] at h
    · cases h
    exact .fixed span scale (Rounding.positive scale) (of_decide_eq_true h)
  · obtain ⟨interval,eq⟩ := Bool.and_eq_true_iff.mp h
    have window := Rounding.window_found interval
    have gaps := of_decide_eq_true eq
    exact .calendar span window (by rw [gaps];exact window.upper) gaps

def interval (u : Measure) (v w : Payload) (d : Duration) (q : Nat) : Bool :=
  match Rounding.civil v,Rounding.civil w with
  | some a,some b =>
    decide (a.time = ({} : Time)) &&
    decide (Add.compute (.dateTime a.date {}) false d = some (.dateTime b.date b.time)) &&
    half u a b q
  | _,_ => false

structure Endpoint (u : Measure) (v w : Payload) (d : Duration) (q : Nat) : Prop where
  reached : ∃ a b, Rounding.civil v = some a ∧ Rounding.civil w = some b ∧
    a.time = ({} : Time) ∧ Add.Added (.dateTime a.date {}) false d (.dateTime b.date b.time) ∧
    Half u a b q

theorem endpoint (ok : interval u v w d q = true) : Endpoint u v w d q := by
  unfold interval at ok
  cases left : Rounding.civil v <;> rw [left] at ok
  · cases ok
  cases right : Rounding.civil w <;> rw [right] at ok
  · cases ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨_,_,left,right,ok.1.1,Add.computed ok.1.2,midpoint ok.2⟩

end JsProof.Objects.Temporal.HalfPoint
