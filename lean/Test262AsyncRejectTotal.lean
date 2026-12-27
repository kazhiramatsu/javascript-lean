import Test262AsyncRejectClient
import Test262AsyncDelegateTotal

/-!
Every configuration has a finished queue, even if the first assertion
fails. In the catch case that failure remains unhandled. The precise
outcome of all allocated promises is part of the statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncReject
open AsyncDelegate (Machine Runs Stored execute_iff rejectedAssertion secondOutcome)
open Async (Outcome unitResult)

def approvals (l : Listener) (ok : Bool) : List Outcome :=
  match l with
  | .inlineThen _ => [if ok then unitResult else rejectedAssertion,unitResult]
  | .separate => [.rejected reason,if ok then unitResult else rejectedAssertion]

def receipts (src : Source) (l : Listener) (ok : Bool) : List Outcome :=
  List.replicate src.base (.rejected reason) ++ approvals l ok ++
    (if ok then [secondOutcome,unitResult,unitResult] else [])

structure Finished (src : Source) (l : Listener) (ok : Bool) (t : Machine) : Prop where
  host : t.host = none
  queue : t.tasks.queue = []
  pending : t.tasks.unhandled = unhandled l src.base ok
  exact : Stored t.tasks 0 (receipts src l ok)

set_option maxHeartbeats 1000000 in
theorem total (src : Source) (l : Listener) (ok : Bool) :
    ∃ s t, launch src reason = some s ∧ Runs s (plan src l ok) t ∧
      Finished src l ok t := by
  rcases src with (_|_|⟨(_|_),_⟩) <;> cases l <;> cases ok
  all_goals first
    | refine ⟨_,_,rfl,(.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) .idle)),rfl,rfl,rfl,?_⟩
    | refine ⟨_,_,rfl,(.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) .idle))),rfl,rfl,rfl,?_⟩
    | refine ⟨_,_,rfl,(.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) .idle)))),rfl,rfl,rfl,?_⟩
    | refine ⟨_,_,rfl,(.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) .idle))))),rfl,rfl,rfl,?_⟩
    | refine ⟨_,_,rfl,(.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) (.next (.reaction rfl rfl rfl) .idle)))))),rfl,rfl,rfl,?_⟩
  all_goals repeat first | exact rfl | refine And.intro rfl ?_

theorem unique {src : Source} {l : Listener} {ok : Bool} {s t : Machine}
    (started : launch src reason = some s) (ran : Runs s (plan src l ok) t) :
    Finished src l ok t := by
  obtain ⟨initial,last,opened,steps,final⟩ := total src l ok
  cases Option.some.inj (opened.symm.trans started)
  have eq := Option.some.inj ((execute_iff.mpr steps).symm.trans (execute_iff.mpr ran))
  exact eq ▸ final

theorem complete_iff {src : Source} {l : Listener} {ok : Bool} {t : Machine}
    (h : Finished src l ok t) :
    (AsyncDelegate.clean t ∧ (plan src l ok).filterMap (report l) = [Async.undef]) ↔
      ok = true := by
  rw [notifications,reports_iff]
  constructor
  · exact And.right
  · intro accepted
    exact ⟨⟨h.host,h.queue,by rw [h.pending,accepted]; rfl⟩,accepted⟩

theorem missed {src : Source} {t : Machine} (h : Finished src .separate false t) :
    t.tasks.unhandled = [src.base+1] ∧
    (plan src .separate false).filterMap (report .separate) = [] :=
  ⟨h.pending,notifications _ _ _⟩

end JsProof.Test262.AsyncReject
