import ObjectTemporalExactBalance

/-!
After the year and month search, the civil date at the chosen month
has already been constrained. The remaining number of days is uniquely
determined by the target day. Moving one further day in the search
direction always overshoots, including when zero months were taken.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
namespace JsProof.Objects.Temporal.Exact
open Rounding (Civil orient toward)

def reaches (since : Bool) (base target days : Int) :=
  base + orient since days = target

theorem reaches_iff {since : Bool} {base target days : Int} :
    reaches since base target days ↔ days = orient since (target - base) := by
  have twice (n : Int) : orient since (orient since n) = n := by
    cases since
    · rfl
    · exact Int.neg_neg _
  constructor
  · intro eq
    unfold reaches at eq
    rw [← eq,Int.add_comm base,Int.add_sub_cancel,twice]
  · intro eq
    unfold reaches
    rw [eq,twice,Int.add_comm,Int.sub_add_cancel]

def pastDay (back : Bool) (base target days : Int) := later back (base + days) target

theorem residual {base target days : Int} (hit : base + days = target) (back : Bool) :
    pastDay back base target days = false ∧
      pastDay back base target (days + orient back 1) = true := by
  unfold pastDay
  rw [← Int.add_assoc,hit]
  cases back
  · exact ⟨decide_eq_false (Int.lt_irrefl _),decide_eq_true (Int.lt_add_of_pos_right _ (by decide : (0:Int) < 1))⟩
  · exact ⟨decide_eq_false (Int.lt_irrefl _),decide_eq_true (Int.sub_lt_self _ (by decide : (0:Int) < 1))⟩

variable {since : Bool} {a b t : Civil} {n : Int} {d : Duration}

theorem Balance.reaches (h : Balance since a b t n d) :
    Exact.reaches since (a.months n).date.epochDays t.date.epochDays d.days :=
  reaches_iff.mpr h.days

theorem Balance.uniqueDays (h : Balance since a b t n d) {z : Int}
    (eq : Exact.reaches since (a.months n).date.epochDays t.date.epochDays z) :
    z = d.days := (reaches_iff.mp eq).trans h.days.symm

theorem Balance.nextDay (h : Balance since a b t n d) :
    pastDay (toward a b) (a.months n).date.epochDays t.date.epochDays
      (orient since d.days + orient (toward a b) 1) = true :=
  (residual h.reaches (toward a b)).2

end JsProof.Objects.Temporal.Exact
