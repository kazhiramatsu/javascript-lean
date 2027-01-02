import FlowClassFactoryInitialize

/-! The right-hand side may allocate a fresh function before OrdinarySet runs. Its closures remain installed across the write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFactory.FactoryFlow
open Objects
open Values (Datum)
open Flow (Runs)
open Flow.Linear (machine)
open StringScripts (World getter)
open StringScripts.StringFlow (V allocate)
open StringCalls (remember)

open StringScripts.StringFlow (fire fires)

def assignment (i : ObjectId) (arg : Datum) (a : Assignment) : Code Unit :=
  (evaluate arg a.rhs).bind fun v =>
  (heap.embed (Flow.OrdinaryAccess.set fire i a.key v (.object i) 3)).bind fun result =>
  Flow.Linear.expectTrue (decide (result = .normal true))

theorem assignment_iff {i arg a f u} :
    Runs machine (assignment i arg a) f () u ↔
    ∃ v t h, Initialized f arg a.rhs v t ∧
      Objects.Set getter t.scope.heap i a.key v (.object i) 3 (.normal true,h) ∧ t.next h = u := by
  rw [assignment,Runs.bind_iff]
  constructor
  · rintro ⟨v,t,init,rest⟩
    obtain ⟨result,_,wrote,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨hit,rfl⟩ := (Flow.Linear.Confirms.test ..).run.mp done
    obtain ⟨h,step,rfl⟩ := heap.frame.mp wrote
    rw [of_decide_eq_true hit] at step
    exact ⟨v,t,h,evaluate_iff.mp init,Objects.set_iff.mpr ((Flow.OrdinaryAccess.set_iff fires ..).mp step),rfl⟩
  rintro ⟨v,t,h,init,write,rfl⟩
  refine ⟨v,t,evaluate_iff.mpr init,Runs.bind_iff.mpr ⟨.normal true,_,heap.frame.mpr ⟨h,?_,rfl⟩,?_⟩⟩
  · exact (Flow.OrdinaryAccess.set_iff fires ..).mpr (Objects.set_iff.mp write)
  exact (Flow.Linear.Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩

end JsProof.Test262.StringFactory.FactoryFlow
