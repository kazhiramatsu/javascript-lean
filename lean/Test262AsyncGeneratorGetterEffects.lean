import Test262AsyncGeneratorGetterAdvance

/-!
The poisoned property belongs to the same promise throughout the call. The initial fulfillment survives both rejection of a fresh request and recovery by catch. Every resolver pair claims at most once, even when a callback returns a promise that requires two further jobs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open PromiseMethod (Job Delta)
variable {p : Program} {js ks : List Job} {s t : State}

theorem Program.Execution.effects (ok : p.Execution js t) :
    Delta ({} : PromiseMethod.World).record t.world.record := by
  obtain ⟨first,began,run⟩ := ok
  apply (launch_segment began).effects.trans
  apply run.monotone (fun w => w.world.record) Delta Delta.refl (fun _ _ _ x y => x.trans y)
  intro w v j js _ step
  exact (step_segment (s := pop w) (p := p) (j := j) step).effects

theorem Program.Execution.once (ok : p.Execution js t) (token : Nat) :
    PromiseMethod.wins token t.world.trace ≤ 1 := by
  obtain ⟨log,eq,_,winners⟩ := ok.effects.winners
  change t.world.trace = log at eq
  rw [eq]
  have n := winners token
  change 0 + _ ≤ _ at n
  rw [Nat.zero_add] at n
  exact n

theorem Program.Execution.preserves (ok : p.Execution js t) :
    t.world.tasks.lookup p.position.broken =
      some (.settled (.fulfilled (.scalar p.source.original))) := by
  obtain ⟨first,began,run⟩ := ok
  obtain ⟨valid,prior⟩ := launched began
  obtain ⟨_,_,change⟩ := job_promises run
  exact change.retain valid prior

theorem Program.Execution.unique (a : p.Execution js s) (b : p.Execution ks t) :
    js = ks ∧ s = t := by
  obtain ⟨_,left,x⟩ := a
  obtain ⟨_,right,y⟩ := b
  cases Option.some.inj (left.symm.trans right)
  exact x.deterministic y

theorem Program.Execution.threshold (ok : p.Execution js t) (fuel : Nat) :
    p.run fuel = some t ↔ js.length ≤ fuel := by
  obtain ⟨s,began,run⟩ := ok
  rw [Program.run,began]
  constructor
  · intro h; exact (run.budget _).mp ⟨t,h⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact run.replay extra

end JsProof.Test262.AsyncGeneratorGetter
