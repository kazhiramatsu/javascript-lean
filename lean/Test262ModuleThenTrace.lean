import Test262ModuleThenJobs

/-!
The trace is independent of evaluator fuel. Each consumer performs
the exact ordered sequence of namespace reads and effects, or forwards
the first assertion failure as a rejected reaction result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleThen
open Values

open Objects

inductive Drives (r : Request) : State → State → Prop where
  | stop : s.engine.queue = [] → Drives r s s
  | step : s.engine.queue = job :: rest → react r s job rest = some t →
      Drives r t last → Drives r s last

theorem driven {r fuel s last} (ok : run r fuel s = some last) : Drives r s last := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [run] at ok
    cases picked : s.engine.queue with
    | nil =>
      rw [picked] at ok
      cases ok
      exact .stop picked
    | cons job rest =>
      rw [picked] at ok
      obtain ⟨t,step,more⟩ := Assign.bind_some_iff.mp ok
      exact .step picked step (ih more)

theorem Drives.unique {r s a b} (x : Drives r s a) (y : Drives r s b) : a = b := by
  induction x generalizing b with
  | stop left =>
    cases y with
    | stop => rfl
    | step right _ _ => cases left.symm.trans right
  | step left act _ ih =>
    cases y with
    | stop right => cases left.symm.trans right
    | step right act' more =>
      cases left.symm.trans right
      cases Option.some.inj (act.symm.trans act')
      exact ih more

theorem Drives.stops {r s a} (h : Drives r s a) : a.engine.queue = [] := by
  induction h with
  | stop h => exact h
  | step _ _ _ ih => exact ih


theorem consume_step {r s input result t}
    (step : deliver r s input .consume = some (result,t)) :
    ∃ b, Processes r r.program.body s.view t.view b ∧
      t.comparisons = b :: s.comparisons ∧
      result = if b then ModuleDynamic.returned else ModuleDynamic.assertionFailed := by
  rw [deliver] at step
  obtain ⟨_,_,step⟩ := Assign.bind_some_iff.mp step
  obtain ⟨⟨u,b⟩,inspected,step⟩ := Assign.bind_some_iff.mp step
  cases step
  exact ⟨b,processed inspected,rfl,rfl⟩

end JsProof.Test262.ModuleThen
