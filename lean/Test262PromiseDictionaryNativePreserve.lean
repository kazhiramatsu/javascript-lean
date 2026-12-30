import Test262PromiseDictionaryNativeQueue

/-!
Every successful reduction preserves the ledger history and its relation to the actual aggregate heap. The terminal reaction checks its exact payload. Hosts cannot report completion by skipping the source callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)

variable {op : Variant} {watch : Observer} {s t : Machine}

def Correct (op : Variant) (watch : Observer) (s : Machine) : Prop :=
  Consistent op s.log ∧ ∀ x ∈ s.checks, watch s.log.active.heap x = true

theorem apply_consistent {e : PromiseDictionaryLedger.Event}
    (ready : Consistent op s.log) (step : applyEvent op s e = some t) : Consistent op t.log ∧
    t.checks = s.checks := by
  unfold applyEvent at step
  obtain ⟨⟨pulse,log⟩,one,step⟩ := Async.bind_some step
  obtain ⟨q,_,step⟩ := Async.bind_some step
  cases step
  exact ⟨(consistent ready one).1,rfl⟩

theorem after_keeps {id : Nat} (ready : Correct op watch s) (step : after s id = some t) :
    Correct op watch t := by
  unfold after at step
  obtain ⟨q,_,step⟩ := Async.bind_some step
  cases step
  exact ready

theorem element_keeps {i : Nat} {r : Async.Outcome}
    (ready : Consistent op s.log) (empty : s.checks = [])
    (step : element op s i r = some t) : Correct op watch t := by
  unfold element at step
  obtain ⟨x,_,step⟩ := Async.bind_some step
  obtain ⟨yes,same⟩ := apply_consistent ready step
  refine ⟨yes,?_⟩
  rw [same,empty]
  intro x h
  cases h

theorem keeps {r : Async.Outcome} {tag : Task}
    (ready : Correct op watch s) (step : dispatch op watch s r tag = some t) :
    Correct op watch t := by
  cases tag with
  | element i ignored =>
    rw [dispatch] at step
    obtain ⟨_,test,step⟩ := Async.bind_some step
    obtain ⟨u,item,step⟩ := Async.bind_some step
    have empty : s.checks = [] := by
      have success := guarded test
      cases seen : s.checks with
      | nil => rfl
      | cons a xs => rw [seen] at success; cases success
    exact after_keeps (element_keeps ready.1 empty item) step
  | delayedReject target x ignored =>
    rw [dispatch] at step
    obtain ⟨_,_,step⟩ := Async.bind_some step
    obtain ⟨q,_,step⟩ := Async.bind_some step
    exact after_keeps (s:={s with jobs:=q}) ready step
  | inspect id =>
    rw [dispatch] at step
    obtain ⟨_,test,step⟩ := Async.bind_some step
    have accepted := guarded test
    rw [Bool.and_eq_true,Bool.and_eq_true] at accepted
    apply after_keeps _ step
    refine ⟨ready.1,?_⟩
    change ∀ y ∈ s.checks ++ [r],watch s.log.active.heap y = true
    cases seen : s.checks with
    | cons a xs =>
      have empty := accepted.1.1
      rw [seen] at empty; cases empty
    | nil =>
      intro y hit
      cases hit with
      | head => exact accepted.2
      | tail _ h => cases h
  | report _ => exact after_keeps (s:={s with reports:=s.reports ++ [r]}) ready step

theorem drained {jobs : List (Async.Job Task)}
    (ready : Correct op watch s) (steps : Reactions.Runs (engine op watch) s jobs t) :
    Correct op watch t := by
  induction steps with
  | idle _ => exact ready
  | @next s t u j js history _ step _ ih =>
    apply ih
    exact keeps (s:=pop s) (r:=j.2) (tag:=j.1) ready step
end JsProof.Test262.PromiseDictionaryNative
