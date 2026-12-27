import Test262AsyncActivationQueue

/-!
Exact job counts include failed clients. Runtime checks are equivalent to
successful executions with sufficient fuel. An unobserved rejection can
invalidate a Script whose only synchronous assertion succeeded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncActivation
variable {c : Client} {s t : World}

theorem Complete.budget (h : Complete c s t) (fuel : Nat) :
    (driver c).run fuel = some t ↔ c.jobs.length ≤ fuel := by
  unfold AsyncEdge.Driver.run
  rw [h.launch]
  constructor
  · exact fun e => (h.jobs.budget fuel).mp ⟨t,e⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact h.jobs.replay extra

theorem Complete.valid (h : Complete c s t) : (driver c).valid t ↔ c.Valid := by
  change (decide (t.data = c.goal) = true ∧ t.tasks.unhandled = []) ↔ _
  rw [decide_eq_true_iff,h.finalData,h.pendingErrors]
  rfl

theorem passes_iff (c : Client) : (driver c).Passes ↔ c.Valid := by
  obtain ⟨s,t,h⟩ := complete c
  constructor
  · intro p
    by_cases ok : (driver c).valid t
    · exact h.valid.mp ok
    · exact False.elim (AsyncEdge.Driver.refute
        ((h.budget _).mpr (Nat.le_refl _)) ok p)
  · exact fun ok => ⟨s,c.jobs,t,h.launch,h.jobs,h.valid.mpr ok⟩

theorem check_iff (c : Client) (fuel : Nat) :
    (driver c).check fuel = true ↔ (driver c).Passes ∧ c.jobs.length ≤ fuel := by
  obtain ⟨s,t,h⟩ := complete c
  constructor
  · intro e
    have good := AsyncEdge.Driver.checked e
    obtain ⟨x,js,y,ex⟩ := good
    have exactRun : AsyncEdge.Execution (driver c) s c.jobs t :=
      ⟨h.launch,h.jobs,h.valid.mpr ((passes_iff _).mp ⟨x,js,y,ex⟩)⟩
    unfold AsyncEdge.Driver.check at e
    cases hx : (driver c).run fuel with
    | none => rw [hx] at e; cases e
    | some last =>
      obtain ⟨u,ks,u0,runs,len⟩ := AsyncEdge.Driver.sound hx
      cases Option.some.inj (u0.symm.trans exactRun.start)
      rw [← (runs.deterministic exactRun.steps).1]
      exact ⟨⟨_,_,_,exactRun⟩,len⟩
  · rintro ⟨p,le⟩
    rw [AsyncEdge.Driver.check,(h.budget fuel).mpr le,Option.any_some]
    exact decide_eq_true (h.valid.mpr ((passes_iff _).mp p))

theorem argument_passes (w : Writes) (strict : Bool) :
    (driver (Program.client strict (.arguments w))).Passes ↔
    w.readParameter strict = num w.expectedParameter ∧
    w.readIndex strict = num w.expectedIndex := by
  rw [← w.both_iff strict,passes_iff]
  suffices ∀ b x, (Client.arguments b x).Valid ↔ b = true ∧ x = some true from
    this (w.invoke strict).first (w.invoke strict).second
  intro b x
  cases b <;> cases x with
  | none => unfold Client.Valid; decide
  | some last => cases last <;> unfold Client.Valid <;> decide

theorem receiver_passes (strict : Bool) :
    (driver (Program.client strict .direct)).Passes ↔ strict = false := by
  rw [passes_iff]
  cases strict <;> unfold Client.Valid <;> decide

theorem rejection_observed :
    let c := Program.client false .expectRejection
    c.returned = .rejected typeError ∧ c.jobs = [(.expectRejection,.rejected typeError)] ∧
    c.exit = ⟨[],[[]]⟩ ∧ (driver c).Passes :=
  ⟨rfl,rfl,rfl,(passes_iff _).mpr ⟨rfl,rfl⟩⟩

/-- Entering the body and evaluating an await operand occur before
Await can enqueue a continuation. With a missing Promise executor
construction throws synchronously, so no await job is created. -/
def orphan : Client := .orphan true (primitiveFailure (operand .missing))

theorem observed_but_unhandled :
    ∃ s t, Complete orphan s t ∧ s.data.checks = [true] ∧
      s.tasks.queue = [] ∧ t.tasks.lookup 0 = some (.settled (.rejected typeError)) ∧
      t.tasks.unhandled = [0] ∧ (driver orphan).accept t.data = true ∧
      (∀ fuel, (driver orphan).run fuel = some t) ∧ ¬ (driver orphan).Passes := by
  obtain ⟨s,t,h⟩ := complete orphan
  refine ⟨s,t,h,?_,h.pending,h.retained,h.pendingErrors,?_,?_,?_⟩
  · rw [h.initial]; rfl
  · rw [h.finalData]; rfl
  · exact fun n => (h.budget n).mpr (Nat.zero_le n)
  · intro ok
    have err : [0] = ([] : List Nat) := ((passes_iff _).mp ok).2
    cases err

end JsProof.Test262.AsyncActivation
