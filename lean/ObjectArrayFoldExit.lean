import ObjectArrayCallbackTrace

/-!
After successful slot reads, a thrown value from a reduction must
come from its last callback. The carried heap is exactly the one
returned with that exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayCallback
open Values

variable {S : Type} {q : Loop S} {s : Progress} {p : Nat} {h t : Heap S}
  {tr : Trail S} {err : Value} {event : Event}

def NormalRead (e : Event) : Prop := ∃ slot, e.slot = .normal slot

theorem fold_never_throws (fold : q.method.folds = true) :
    q.finish s ≠ .throwValue err := by
  unfold Loop.finish
  cases kind : q.method <;> rw [kind] at fold <;> try cases fold
  all_goals cases s.accumulator <;> intro bad <;> cases bad

theorem result_never_throws {x v k}
    (fold : q.method.folds = true) :
    q.result h s k x v ≠ some (.throwValue err,t) := by
  rw [Loop.result]
  cases kind : q.method <;> rw [kind] at fold <;> try cases fold
  all_goals intro bad; cases bad

theorem tick_threw {step : Tick S} (fold : q.method.folds = true)
    (tick : q.tick h s p = some step)
    (last : nextStep step.result = .finish (.throwValue err))
    (found : NormalRead step.event) :
    ∃ fn prior, step.event.call = some fn ∧
      q.ops.invoke prior fn = some (.throwValue err,step.heap) := by
  obtain ⟨event,result,t⟩ := step
  dsimp only at last
  cases result with
  | typeError => cases last
  | normal answer => cases answer <;> cases last
  | throwValue raised =>
    cases last
    obtain ⟨⟨slot,u⟩,_,ran,eq⟩ := tick_iff.mp tick
    obtain ⟨value,normal⟩ := found
    rw [eq] at normal
    cases normal
    cases value with
    | none => cases ran
    | some x =>
      change q.present u s (q.window.index p) x = some (.throwValue err,t) at ran
      rw [Loop.present] at ran
      cases planned : q.callFor s (q.window.index p) x with
      | none => rw [planned] at ran;cases ran
      | some fn =>
        rw [planned] at ran
        obtain ⟨⟨answer,after⟩,invoked,done⟩ := Assign.bind_some_iff.mp ran
        cases answer with
        | normal v => exact False.elim (result_never_throws fold done)
        | typeError => cases done
        | throwValue =>
          cases done
          exact ⟨fn,u,by rw [eq];exact planned,invoked⟩

theorem Visits.thrown_last (path : Visits q h s p tr)
    (fold : q.method.folds = true)
    (reads : ∀ e ∈ tr.events, NormalRead e) (failed : tr.result = .throwValue err) :
    ∃ earlier last fn prior, tr.events = earlier ++ [last] ∧ last.call = some fn ∧
      q.ops.invoke prior fn = some (.throwValue err,tr.heap) := by
  induction path with
  | done => exact False.elim (fold_never_throws fold failed)
  | stop _ tick stop =>
    dsimp only at failed
    rw [failed] at stop
    obtain ⟨fn,u,called,ran⟩ := tick_threw fold tick stop
      (reads _ (List.mem_cons_self ..))
    exact ⟨[],_,fn,u,rfl,called,ran⟩
  | more _ _ _ _ ih =>
    obtain ⟨earlier,last,fn,prior,trace,called,ran⟩ :=
      ih (fun _ mem => reads _ (List.mem_cons_of_mem _ mem)) failed
    exact ⟨_ :: earlier,last,fn,prior,congrArg (List.cons _) trace,called,ran⟩

end JsProof.Objects.ArrayCallback
