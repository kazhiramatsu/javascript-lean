import ObjectTemporalExactMaximal

/-!
Balance the remaining signed clock difference after counting whole
calendar months. Check both coordinates against the proposed result.
The time fields use division toward zero for negative intervals.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Exact
open Rounding (Civil orient toward)
open Options (Measure)

open ISO.Bounds (decompose)

def compose (since : Bool) (a b : Civil) (n : Int) : Duration :=
  let rest := decompose .day (orient since (b.epoch - (a.months n).epoch))
  {rest with years := orient since (n.tdiv 12), months := orient since (n.tmod 12)}

def matchesDate (since : Bool) (a t : Civil) (n : Int) (d : Duration) :=
  d.valid && decide (d.days = orient since (t.date.epochDays - (a.months n).date.epochDays))

def finish (since : Bool) (a b t : Civil) (n : Int) :=
  let d := compose since a b n
  if good a b t n && matchesDate since a t n d then some d else none

def calendar (since : Bool) (a b : Civil) : Option Duration :=
  (adjust a b).bind (fun t => finish since a b t (candidate (toward a b) a t))

structure Balance (since : Bool) (a b t : Civil) (n : Int) (d : Duration) : Prop where
  valid : d.valid = true
  fields : d = compose since a b n
  years : d.years * 12 + d.months = orient since n
  days : d.days = orient since (t.date.epochDays - (a.months n).date.epochDays)
  elapsed : d.normalized = orient since (b.epoch - (a.months n).epoch)

def Calendar (since : Bool) (a b : Civil) (d : Duration) :=
  ∃ t n, Split a b t n ∧ Balance since a b t n d

variable {since : Bool} {a b t : Civil} {n : Int} {d : Duration}

theorem balanced (months : Split a b t n)
    (ok : matchesDate since a t n (compose since a b n) = true) :
    Balance since a b t n (compose since a b n) := by
  obtain ⟨valid,days⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨valid,rfl,?_,of_decide_eq_true days,?_⟩
  · change orient since (n.tdiv 12) * 12 + orient since (n.tmod 12) = orient since n
    cases since
    · exact months.exact
    · change -(n.tdiv 12) * 12 + -(n.tmod 12) = -n
      rw [Int.neg_mul,← Int.neg_add,months.exact]
  · exact ISO.Bounds.decompose_total .day _

theorem finished (adj : adjust a b = some t) (ok : finish since a b t n = some d) :
    Calendar since a b d := by
  unfold finish at ok
  dsimp only at ok
  split at ok
  · next h =>
    obtain ⟨test,accepted⟩ := Bool.and_eq_true_iff.mp h
    cases ok
    have pair := Exact.split adj test
    exact ⟨t,n,pair,balanced pair accepted⟩
  · cases ok

theorem next {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (ok : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

theorem exact_calendar (ok : calendar since a b = some d) : Calendar since a b d := by
  unfold calendar at ok
  obtain ⟨_,adj,good⟩ := next ok
  exact finished adj good

end JsProof.Objects.Temporal.Exact
