import Test262AsyncDelegateArrival

/-!
The native queue can be run to completion for every supported answer
and client, including a failed assertion. Give the exact outcome of every
allocated promise, not only the final $DONE argument.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncDelegate
open Async (Outcome unitResult)

def Stored (q : Tasks) (i : Nat) : List Outcome → Prop
  | [] => q.fresh = i
  | x::xs => q.lookup i = some (.settled x) ∧ Stored q (i+1) xs

theorem Stored.all {q : Tasks} {xs : List Outcome} {i : Nat}
    (ok : Stored q i xs) (j : Nat) (lo : i ≤ j) (hi : j < q.fresh) :
    ∃ v, q.lookup j = some (.settled v) := by
  induction xs generalizing i with
  | nil =>
    rw [Stored] at ok
    rw [ok] at hi
    exact False.elim (Nat.not_lt_of_ge lo hi)
  | cons x xs ih =>
    rw [Stored] at ok
    cases Nat.eq_or_lt_of_le lo with
    | inl h => exact ⟨x,h ▸ ok.1⟩
    | inr h => exact ih ok.2 h

def Delay.answers : Delay → List Outcome
  | .none => []
  | .awaiting r | .assimilating _ r => [r.outcome]

def receipts (d : Delay) (a : Answer) (r : Route) : List Outcome :=
  a.outcome :: d.answers ++ [r.output,unitResult] ++
    (if r = .retry then [secondOutcome,unitResult,unitResult] else [])

def Finished (d : Delay) (a : Answer) (r : Route) (t : Machine) : Prop :=
  clean t ∧ Stored t.tasks 0 (receipts d a r)

theorem response (d : Delay) (a : Answer) (r : Route) :
    ∃ t, Runs (readyClient d a r.handler) (respond d.base a r) t ∧
      Finished d a r t := by
  cases d <;> cases r
  all_goals first
    | refine ⟨_,.next (.reaction rfl rfl rfl)
        (.next (.reaction rfl rfl rfl) .idle),⟨rfl,rfl,rfl⟩,?_⟩
    | refine ⟨_,.next (.reaction rfl rfl rfl)
        (.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl)
        (.next (.reaction rfl rfl rfl) .idle))),⟨rfl,rfl,rfl⟩,?_⟩
  all_goals repeat first | exact rfl | refine And.intro rfl ?_

theorem schedule_total (d : Delay) (a : Answer) (r : Route) :
    ∃ s t, launch d a r.handler = some s ∧
      Runs s (schedule d a r) t ∧ Finished d a r t := by
  obtain ⟨s,start,wake⟩ := arrival d a r.handler
  obtain ⟨t,reply,done⟩ := response d a r
  exact ⟨s,t,start,wake.join reply,done⟩

theorem schedule_unique {d : Delay} {a : Answer} {r : Route} {s t : Machine}
    (start : launch d a r.handler = some s) (steps : Runs s (schedule d a r) t) :
    Finished d a r t := by
  obtain ⟨initial,final,opens,runs,done⟩ := schedule_total d a r
  have same := Option.some.inj (opens.symm.trans start)
  cases same
  have last := Option.some.inj ((execute_iff.mpr runs).symm.trans (execute_iff.mpr steps))
  exact last ▸ done

end JsProof.Test262.AsyncDelegate
