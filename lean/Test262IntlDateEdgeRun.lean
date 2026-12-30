import Test262IntlDateEdgeArithmetic
import Test262IntlDateZonedDispatch

/-!
A checked assertion has the stated outcome for every Date.now reading and for all matching date partitions. Reversing a range cannot cause a failure unless an endpoint itself fails. Invalid cases allocate a fresh RangeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateEdge
open Values Objects


open Intl.DateClip (returned raised inputs Returned Raised)
open IntlDateZoned (Dispatched dispatched)

def Row.before (r : Row) (now : Clock) := r.left.number now
def Row.after (r : Row) (now : Clock) := r.right.map (fun p => p.number now)
def Row.fails (r : Row) := r.left.invalid || r.right.any Point.invalid
def Row.matching (range : Bool) (r : Row) :=
  decide (r.right.isSome = range) && (range || !r.left.used)

def answer (r : Row) (now : Clock) : Option Intl.DateClip.Window :=
  if r.fails then none else some (r.left.instant now,r.right.map (fun p => p.instant now))

theorem normalized (r : Row) (now : Clock) :
    inputs (r.before now) (r.after now) = answer r now := by
  rcases r with ⟨x,y,b⟩
  cases y with
  | none =>
    change Intl.DateClip.clipped (Dates.TimeClip.run (x.number now)) none = _
    rw [clip,stamp,answer,Row.fails]
    change Intl.DateClip.clipped
        (if x.invalid then Dates.Epoch.invalid else Dates.Epoch.finite (x.instant now)) none =
      if x.invalid || false then none else some (x.instant now, none)
    cases x.invalid <;> rfl
  | some z =>
    change Intl.DateClip.clipped (Dates.TimeClip.run (x.number now))
      (some (Dates.TimeClip.run (z.number now))) = _
    rw [clip,clip,stamp,stamp,answer,Row.fails]
    change Intl.DateClip.clipped
        (if x.invalid then Dates.Epoch.invalid else Dates.Epoch.finite (x.instant now))
        (some (if z.invalid then Dates.Epoch.invalid else Dates.Epoch.finite (z.instant now))) =
      if x.invalid || z.invalid then none else some (x.instant now,some (z.instant now))
    cases x.invalid <;> cases z.invalid <;> rfl

def Row.Correct (r : Row) (now : Clock) :=
  (inputs (r.before now) (r.after now)).isNone = r.throws

theorem correct_iff (r : Row) (now : Clock) : r.Correct now ↔ r.fails = r.throws := by
  rw [Row.Correct,normalized,answer]
  cases r.fails <;> exact Iff.rfl

def Run (parts : Bool) (r : Row) (now : Clock) :=
  if r.throws then Raised parts (r.before now) (r.after now)
  else ∃ w, answer r now = some w ∧ Returned parts (r.before now) (r.after now) w

def accepts (range : Bool) (r : Row) := r.matching range && decide (r.fails = r.throws)
def verify (p : Program) := !p.rows.isEmpty && p.rows.all (accepts p.range)

structure Effect (p : Program) (r : Row) (now : Clock) : Prop where
  method : r.matching p.range = true
  before : Computed r.left (r.left.instant now)
  after : ∀ z, r.right = some z → Computed z (z.instant now)
  status : r.Correct now
  output : Run p.parts r now

theorem effect {p : Program} {r} (h : accepts p.range r = true) (now : Clock) : Effect p r now := by
  rw [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1,computed ..,fun z _ => computed ..,(correct_iff ..).mpr h.2,?_⟩
  have exactAnswer := normalized r now
  rw [answer,h.2] at exactAnswer
  unfold Run
  cases status : r.throws <;> rw [status] at exactAnswer
  · refine ⟨_,?_,returned exactAnswer _⟩
    rw [answer,h.2,status];rfl
  · exact raised exactAnswer _

structure Passed (p : Program) : Prop where
  initialized : ∀ s proto, Dispatched s proto
  nonempty : p.rows.isEmpty = false
  checked : ∀ now r, r ∈ p.rows → Effect p r now

theorem verified {p} (done : verify p = true) : Passed p := by
  obtain ⟨someRows,rows⟩ := Bool.and_eq_true_iff.mp done
  exact ⟨dispatched,(Bool.not_eq_true' _).mp someRows,fun now r seen =>
    effect ((Values.checked_all ..).mp rows r seen) now⟩

end JsProof.Test262.IntlDateEdge
