import FlowAsyncPromiseFinallyDispatch
import FlowLinearPause
import Test262AsyncPromiseFinallySame

/-!
The count and reuse observations are available before the observer job,
without requiring the assertion in that observer to succeed. Both cuts
use the same launch plan and job handlers as the completed trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseFinallyComposition
open AsyncPromiseFinally
open PromiseMethod (World Job Pair)
open Async (Outcome)
open Flow.Linear (effect store expansion fetch insist)


def Pause (f : File) (n : Nat) (t : State) :=
  ∃ first, LinearJobs.Launch.Cut (launch f) (processor f) (initial f) () first n t

theorem prefix_iff {f : File} {n : Nat} {s t : State} :
    LinearJobs.Prefix (processor f ()) s n t ↔ advance f s n = some t := by
  induction n generalizing s with
  | zero => rw [LinearJobs.prefix_zero,advance,Option.some.injEq]
  | succ n ih =>
    rw [LinearJobs.prefix_succ,advance]
    constructor
    · rintro ⟨u,h,k⟩
      change f.engine.step s = some u at h
      rw [h]
      exact ih.mp k
    · intro h
      obtain ⟨u,left,right⟩ := Async.bind_some h
      exact ⟨u,left,ih.mpr right⟩

theorem pause_iff {f : File} {n : Nat} {t : State} : Pause f n t ↔ f.pause n = some t := by
  rw [File.pause]
  constructor
  · rintro ⟨s,h⟩
    rw [LinearJobs.Launch.cut_iff,← Flow.Linear.runs_iff,Flow.Linear.store_iff,
      launch_eq,prefix_iff] at h
    rw [h.1]
    exact h.2
  · intro h
    obtain ⟨s,entry,done⟩ := Async.bind_some h
    refine ⟨s,?_⟩
    rw [LinearJobs.Launch.cut_iff,← Flow.Linear.runs_iff,Flow.Linear.store_iff,launch_eq,prefix_iff]
    exact ⟨entry,done⟩

theorem counted (seed : Seed) (expected : Nat) :
    let f := File.count seed expected
    ∃ s, Pause f 4 s ∧ Counted f s := by
  obtain ⟨s,cut,h⟩ := seven seed expected
  exact ⟨s,pause_iff.mpr cut,h⟩

theorem reused (b : Bool) (n total hits index : Nat) :
    let f := File.reuse b n total hits index
    ∃ s, Pause f 4 s ∧ Reused f s := by
  obtain ⟨s,cut,h⟩ := five b n total hits index
  exact ⟨s,pause_iff.mpr cut,h⟩

theorem retained (n total hits index : Nat) :
    ∃ s, Pause (.reuse true n total hits index) 4 s ∧
      (∃ c, s.on 1 = [c] ∧ (c.get false).bind Generated.invoke = some (.rejected original)) ∧
      s.world.tasks.lookup 2 = some (.settled (.rejected (PromiseMethod.number n))) := by
  obtain ⟨s,cut,h⟩ := reused true n total hits index
  exact ⟨s,cut,saved_thrower h⟩

end JsProof.Test262.AsyncPromiseFinallyComposition
