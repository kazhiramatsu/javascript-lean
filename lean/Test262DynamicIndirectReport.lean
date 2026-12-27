import Test262DynamicIndirectJobs

/-!
A failed final check rejects the async callback. When that callback was able to resume first, its rejection can be temporarily unhandled. Adoption and the final rejection handler consume it, and the Script promise itself fulfills. The observed $DONE argument still records failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicIndirect
open ModuleDynamic (returned)
open ModuleImportSpace (result)
open Objects.Assign (bind_some_iff)

theorem Paused.transient {t e s} (h : Paused t e s) (ready : t.ready = true) :
    ∃ u, resume s false = some u ∧ u.unhandled = [4] ∧
      ∃ v, adopt u = some v ∧ v.unhandled = [] ∧ v.queue = [(.forward,result false)] := by
  have a := h.first
  have b := h.launched
  cases t <;> cases ready <;> cases a <;> cases b <;> exact ⟨_,rfl,rfl,_,rfl,rfl,rfl⟩

theorem Paused.pending {t e s} (h : Paused t e s) (pending : t.ready = false) :
    resume s true = none ∧
      ∃ u, adopt s = some u ∧ u.lookup 4 = some (.pending [.forward]) ∧
        u.lookup 1 = some (.pending [.resume]) ∧ u.queue = [] := by
  have a := h.first
  have b := h.launched
  cases t <;> cases pending <;> cases a <;> cases b <;> exact ⟨rfl,_,rfl,rfl,rfl,rfl⟩

def expected (passed : Bool) : Async.Value :=
  if passed then .scalar .undef else .testError 0

structure Complete (passed : Bool) (r : Report) : Prop where
  main : r.main = .promise 3
  observed : r.notices = [[expected passed]]
  outer : r.state.lookup 0 = some (.settled DynamicIndirect.outer)
  inner : r.state.lookup 1 = some (.settled DynamicIndirect.inner)
  chained : r.state.lookup 2 = some (.settled (result passed))
  observer : r.state.lookup 3 = some (.settled returned)
  callback : r.state.lookup 4 = some (.settled (result passed))
  forwarded : r.state.lookup 5 = some (.settled returned)
  idle : r.state.queue = []
  handled : r.state.unhandled = []

structure Trace (t : Timing) (passed : Bool) (r : Report) : Prop where
  execution : ∃ e s u v, Paused t e s ∧ proceed t s passed = some u ∧ Delivered passed u ∧
    forward u = some v ∧ v.queue = [(.done,result passed)] ∧ done v = some r
  last : Complete passed r

theorem trace (t : Timing) (passed : Bool) :
    ∃ r, drive t 1 passed = some r ∧ Trace t passed r := by
  obtain ⟨e,s,paused⟩ := pause t
  obtain ⟨u,run,after⟩ := paused.propagated passed
  have final : ∃ v r, forward u = some v ∧ v.queue = [(.done,result passed)] ∧
      done v = some r ∧ Complete passed r := by
    have a := paused.first
    have b := paused.launched
    cases t <;> cases a <;> cases b <;> cases passed <;> cases run <;>
      exact ⟨_,_,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨v,r,forwarded,job,exit,ok⟩ := final
  refine ⟨r,?_,⟨e,s,u,v,paused,run,after,forwarded,job,exit⟩,ok⟩
  unfold drive
  refine bind_some_iff.mpr ⟨_,paused.first,?_⟩
  refine bind_some_iff.mpr ⟨_,paused.launched,?_⟩
  refine bind_some_iff.mpr ⟨_,run,?_⟩
  exact bind_some_iff.mpr ⟨_,forwarded,exit⟩

theorem refuted (t : Timing) :
    ∃ r, drive t 1 false = some r ∧ r.notices = [[.testError 0]] ∧
      r.state.unhandled = [] ∧ r.state.lookup 3 = some (.settled returned) := by
  obtain ⟨r,run,h⟩ := trace t false
  exact ⟨r,run,h.last.observed,h.last.handled,h.last.observer⟩

end JsProof.Test262.DynamicIndirect
