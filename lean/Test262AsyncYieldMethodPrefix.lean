import Test262AsyncEdgeComplete

/-!
Reusable prefix execution for finite Promise clients. The same trace argument applies to successful and failing assertion outcomes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPrefix
open AsyncEdge
variable {K D : Type} {d : Driver K D}

/-- Execute exactly n jobs, declining a queue that goes empty early. -/
def walk (d : Driver K D) : Nat → Option (World K D)
  | 0 => d.launch
  | n+1 => do d.engine.step (← walk d n)

theorem walk_run {n : Nat} {t : World K D} (h : walk d n = some t) (m : Nat) :
    d.run (n + m) = d.engine.run t m := by
  induction n generalizing t m with
  | zero =>
    change d.launch = some t at h
    rw [Nat.zero_add,Driver.run,h]
    rfl
  | succ n ih =>
    rw [walk] at h
    obtain ⟨s,first,step⟩ := bind_some h
    change d.engine.step s = some t at step
    rw [Nat.succ_add,← Nat.add_succ,ih first (m+1)]
    cases q : d.engine.queue s with
    | nil => rw [Reactions.Engine.step,q] at step; contradiction
    | cons j js =>
      rw [Reactions.Engine.next q]
      rw [Reactions.Engine.step,q] at step
      change d.engine.handle (d.engine.pop s) j = some t at step
      rw [step]
      rfl

def Summary (s : D) (w : Option (World K D)) : Prop :=
  ∃ t, w = some t ∧ t.data = s ∧ t.tasks.queue = [] ∧ t.tasks.unhandled = []

theorem trail (path : D → List K)
    (log : ∀ s t j, d.engine.handle (d.engine.pop s) j = some t →
      path t.data = path s.data ++ [j.1])
    {s t : World K D} {js : List (Async.Job K)} (h : Reactions.Runs d.engine s js t) :
    path t.data = path s.data ++ js.map Prod.fst := by
  induction h with
  | idle => exact (List.append_nil _).symm
  | next _ step _ ih =>
    rw [ih,log _ _ _ step,List.append_assoc,List.map_cons]
    rfl

theorem total (path : D → List K)
    (init : ∀ s, d.launch = some s → path s.data = [])
    (log : ∀ s t j, d.engine.handle (d.engine.pop s) j = some t →
      path t.data = path s.data ++ [j.1])
    {n : Nat} {last : D} (size : (path last).length = n) (h : Summary last (d.run n)) :
    Total d n last := by
  obtain ⟨t,run,eq,_,unhandled⟩ := h
  obtain ⟨s,js,start,steps,_⟩ := Driver.sound run
  refine ⟨s,start,js,t,steps,?_,eq,unhandled⟩
  have trace := trail path log steps
  rw [init _ start,List.nil_append,eq] at trace
  have len := congrArg List.length trace
  rw [size,List.length_map] at len
  exact len.symm

theorem data_unique {s t : World K D} {js : List (Async.Job K)} {n : Nat} {last : D}
    (history : Total d n last) (run : Execution d s js t) : t.data = last := by
  obtain ⟨w,init,_,u,steps,_,out,_⟩ := history
  have first := Option.some.inj (init.symm.trans run.start)
  subst w
  have final := (steps.deterministic run.steps).2
  subst u
  exact out

end JsProof.Test262.AsyncPrefix
