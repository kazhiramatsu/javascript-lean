import FlowCallbackEntry

/-! A callback can be reached only with the selected closure. Bounded
array invocation preserves the complete probe log, including holes and
uncalled reduction seeds, in addition to the result and final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Callback.Entry

open Profile (Call Store)
open Objects.ArrayCallback (Ops Trail Event)
open Observation (exit)
variable {S F A : Type}

variable {body : Body S F} {fn : F} {ops : Ops S}
  {s t : Profile.State S} {q : F × Call} {x : Profile.Code S A}

theorem visits_iff (ok : Implements body fn ops) :
    Visits (machine body).expand (inside fn x) s q t ↔
      q.1 = fn ∧ Visits (Profile.machine ops).expand x s q.2 t := by
  have left : ∀ c u op v, Visits (Profile.machine ops).expand
      ((Profile.machine ops).expand c) u op v → False := by
    intro c u op v visit
    change Visits _ (.action _ _) u op v at visit
    rw [Plan.action] at visit
    cases visit with
    | read step =>
      dsimp only at step
      split at step
      · cases step
      · cases step with | write leaf => cases leaf
  have right : ∀ c u op v, Visits (machine body).expand
      ((machine body).expand (fn,c)) u op v → False :=
    fun _ _ _ _ visit => Linear.Port.visits visit
  have path := RequestMap.visits_iff (compatible ok) left right (x := x) (i := q)
    (s := s) (t := t)
  constructor
  · intro visit
    obtain ⟨c,rfl,old⟩ := path.mp visit
    exact ⟨rfl,old⟩
  · rintro ⟨eq,visit⟩
    exact path.mpr ⟨q.2,Prod.ext eq.symm rfl,visit⟩

def invoke (fn : F) (ops : Ops S) (r : Profile.Input) (limit : Nat) :
    Code S F (Objects.Completion Val) :=
  inside fn (Profile.bounded ops r limit)

variable {r : Profile.Input} {limit : Nat} {h u : Store S}
  {log : List Event} {answer : Objects.Completion Val}

theorem invoke_iff (ok : Implements body fn ops) :
    Runs (machine body) (invoke fn ops r limit) ⟨h,log⟩ answer t ↔
      ∃ tr, Objects.ArrayCallback.Executes ops h r tr ∧ tr.events.length ≤ limit ∧
        tr.result = answer ∧ t = ⟨tr.heap,tr.events.reverse ++ log⟩ := by
  rw [invoke,runs_iff ok,Profile.bounded_iff]
  constructor
  · rintro ⟨tr,hit,out,post⟩
    obtain ⟨run,n⟩ := Objects.ArrayCallback.run_iff.mp hit
    exact ⟨tr,run,n,out,post⟩
  · rintro ⟨tr,run,n,out,post⟩
    exact ⟨tr,Objects.ArrayCallback.run_iff.mpr ⟨run,n⟩,out,post⟩

theorem invoke_result (ok : Implements body fn ops) :
    (∃ seen, Runs (machine body) (invoke fn ops r limit) ⟨h,log⟩ answer ⟨u,seen⟩) ↔
      Objects.ArrayCallback.invoke ops h r limit = some (answer,u) := by
  constructor
  · rintro ⟨seen,run⟩
    exact (Profile.Accounts.bounded ops h r limit log answer u).mp
      ⟨seen,(runs_iff ok).mp run⟩
  · intro hit
    obtain ⟨seen,run⟩ := (Profile.Accounts.bounded ops h r limit log answer u).mpr hit
    exact ⟨seen,(runs_iff ok).mpr run⟩

end JsProof.Flow.Callback.Entry
