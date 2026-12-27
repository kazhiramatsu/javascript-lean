import Test262AsyncEdgeQueue

/-!
A completed run can have a failed assertion. The witness below fixes the
exact final data and number of jobs before looking at acceptance. This
permits both a positive decision and an operational refutation from the
same normalization theorem.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncEdge
open Reactions
variable {K D : Type}

def Drains (d : Driver K D) (s : World K D) (count : Nat) (final : D) : Prop :=
  ∃ jobs t, Runs d.engine s jobs t ∧ jobs.length = count ∧
    t.data = final ∧ t.tasks.unhandled = []

def Total (d : Driver K D) (count : Nat) (final : D) : Prop :=
  ∃ s, d.launch = some s ∧ Drains d s count final

variable {d : Driver K D} {s t : World K D} {n : Nat} {y : D}

theorem Drains.idle (empty : s.tasks.queue = []) (ok : s.tasks.unhandled = []) :
    Drains d s 0 s.data :=
  ⟨[],s,.idle empty,rfl,rfl,ok⟩

theorem Drains.next {j : Async.Job K} {js : List (Async.Job K)}
    (queue : s.tasks.queue = j :: js)
    (step : d.engine.handle (pop s) j = some t)
    (rest : Drains d t n y) : Drains d s (n+1) y := by
  obtain ⟨jobs,last,steps,count,final,handled⟩ := rest
  exact ⟨j :: jobs,last,.next queue step steps,congrArg Nat.succ count,final,handled⟩

theorem Total.exact (ok : Total d n y) :
    ∃ t, t.data = y ∧ t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
      ∀ fuel, d.run fuel = some t ↔ n ≤ fuel := by
  obtain ⟨first,start,jobs,last,steps,count,final,handled⟩ := ok
  refine ⟨last,final,steps.empty,handled,?_⟩
  intro fuel
  rw [Driver.run,start,← count]
  constructor
  · exact fun h => (steps.budget fuel).mp ⟨last,h⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact steps.replay extra

theorem Total.budget (ok : Total d n y) (fuel : Nat) :
    (∃ u, d.run fuel = some u) ↔ n ≤ fuel := by
  obtain ⟨_,start,_,_,steps,count,_,_⟩ := ok
  rw [Driver.run,start,← count]
  exact steps.budget fuel

theorem Total.check_iff (ok : Total d n y) :
    d.check n = true ↔ d.accept y = true := by
  obtain ⟨last,final,_,handled,atFuel⟩ := ok.exact
  rw [Driver.check,(atFuel n).mpr (Nat.le_refl _),Option.any_some]
  constructor
  · intro h
    rw [← final]
    exact (of_decide_eq_true h).1
  · intro h
    rw [← final] at h
    exact decide_eq_true ⟨h,handled⟩

theorem Total.passes_iff (ok : Total d n y) :
    d.Passes ↔ d.accept y = true := by
  constructor
  · intro success
    obtain ⟨last,final,_,_,atFuel⟩ := ok.exact
    rw [← final]
    have valid : d.valid last := by
      by_cases accepted : d.valid last
      · exact accepted
      · exact False.elim (Driver.refute ((atFuel n).mpr (Nat.le_refl _)) accepted success)
    exact valid.1
  · intro h
    exact Driver.checked (ok.check_iff.mpr h)

theorem allowed {q : Prop} [Decidable q] (ok : q) : (guard q : Option Unit) = some () := by
  rw [guard,ite_eq_left ok]
  rfl

theorem settled {s : Async.State K} {id : Nat} {ks : List K} {r : Async.Outcome}
    (pending : s.lookup id = some (.pending ks)) (supported : r.supported = true) :
    issue s [.settle id r] = some (s.notify id ks r) := by
  rw [issue,Op.apply,Async.State.settle_pending pending r supported]
  rfl

theorem delivered {s : Async.State K} {id : Nat} {ks : List K} {r : Async.Outcome} (data : D)
    (pending : s.lookup id = some (.pending ks)) (supported : r.supported = true) :
    send s (some (data,[.settle id r])) = some (World.mk data (s.notify id ks r)) := by
  change (issue s [.settle id r] >>= fun tasks => some (World.mk data tasks)) = _
  rw [settled pending supported]
  rfl

end JsProof.Test262.AsyncEdge
