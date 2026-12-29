import Test262TemporalBoundaryRead

/-!
Every update in the while loop uses the most recent date. A positive
check reconstructs the finite chain of calls, followed by a failed
strict inequality on the first day. Reaching the search bound cannot
establish a result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)

abbrev Valid (p : Params) (v : DateValue) := Shift.Valid p.system p.kind v
abbrev Step (p : Params) (sub : Bool) (v : DateValue) (d : Amount) (u : DateValue) :=
  Shift.Applied p.system p.kind v d sub false (.normal u)

def call (p : Params) (sub : Bool) (v : DateValue) (d : Amount) : Option DateValue :=
  match Shift.perform p.system p.kind v d sub false with
  | some (.normal u) => some u
  | _ => none

def one (sub forward : Bool) : Amount :=
  {days := if sub = forward then -1 else 1}

theorem signed (sub forward : Bool) :
    (one sub forward).orient sub = one false forward := by
  cases sub <;> cases forward <;> rfl

variable {p : Params} {sub : Bool} {v t u : DateValue} {d : Amount}

theorem called (input : Valid p v) (ok : call p sub v d = some u) : Step p sub v d u := by
  unfold call at ok
  split at ok
  · next eq =>
    cases ok
    exact Shift.applied input eq
  · contradiction

/-- A do-while expression for the initial update followed by the
source while loop. The tested value is always the latest result. -/
def seek (p : Params) (sub : Bool) : Nat → DateValue → Option DateValue
  | 0,_ => none
  | n+1,v => do
    let t ← call p sub v (one sub true)
    if t.place.day = 1 then return t
    seek p sub n t

inductive Walk (p : Params) (sub : Bool) : DateValue → DateValue → Prop where
  | last {v u : DateValue} (step : Step p sub v (one sub true) u) (first : u.place.day = 1) :
      Walk p sub v u
  | another {v t u : DateValue} (step : Step p sub v (one sub true) t) (again : t.place.day ≠ 1)
      (rest : Walk p sub t u) : Walk p sub v u

theorem walk {n : Nat} (input : Valid p v) (ok : seek p sub n v = some u) :
    Walk p sub v u := by
  induction n generalizing v with
  | zero => contradiction
  | succ n ih =>
    rw [seek] at ok
    obtain ⟨t,call,ok⟩ := Shift.unpack ok
    have step := called input call
    split at ok
    · next one =>
      cases ok
      exact .last step one
    · next other => exact .another step other (ih step.kept ok)

theorem Walk.ends (go : Walk p sub v u) : Valid p u ∧ u.place.day = 1 := by
  induction go with
  | last step first => exact ⟨step.kept,first⟩
  | another _ _ _ ih => exact ih

def bound (a b : DateValue) : Bool :=
  match CalendarMonth.width b.calendarYear.widths (b.place.month-1) with
  | none => false
  | some w => decide (b.place.day = min a.place.day w)

structure Minimum (a b : DateValue) : Prop where
  matchesDay : ∃ n, CalendarMonth.width b.calendarYear.widths (b.place.month-1) = some n ∧
    b.place.day = min a.place.day n

theorem minimum (ok : bound v t) : Minimum v t := by
  unfold bound at ok
  split at ok
  · contradiction
  · next n width => exact ⟨_,width,of_decide_eq_true ok⟩

def expected (p : Params) (v : DateValue) : TemporalMerge.Expected :=
  ⟨v.read p.system p.kind,false⟩

theorem observed (live : Valid p u) {e : TemporalMerge.Expected} (ok : e.ok p u) :
    TemporalMerge.Observed e p u := by
  obtain ⟨eq,ref⟩ := Bool.and_eq_true_iff.mp ok
  have view : u.read p.system p.kind = e.view := of_decide_eq_true eq
  obtain ⟨ty,day,clock⟩ := TemporalMerge.projection p.kind u
  obtain ⟨fields,time⟩ := live.read
  refine ⟨TemporalMerge.reference_day ref,ty,?_,?_⟩
  · unfold decode at fields ⊢
    rw [day,← view]
    exact fields
  · rw [clock,← view,time]

end JsProof.Test262.TemporalBoundary
