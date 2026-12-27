import Test262AsyncDelegateTotal

/-!
Source evaluation retains a witness for every accepted run. The optional
phases represent unsupported syntax/semantics. A failed observer instead
has a completed, replayable schedule and a distinct $DONE outcome.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate

def Process.timeline (t : Process) (c : Client) := schedule t.delay t.answer c.route

def Process.opening (t : Process) (p : Program) :=
  launch t.delay t.answer p.observer.tail

def Process.accept (t : Process) (c : Client) (last : Machine) : Prop :=
  clean last ∧ (t.timeline c).filterMap Step.notification = [Async.undef]

instance (t : Process) (c : Client) (last : Machine) : Decidable (t.accept c last) := by
  unfold Process.accept
  infer_instance

def Program.check (p : Program) : Bool :=
  (activate p).any fun o =>
    syncCheck p o &&
    (advance p.setup o).any fun t =>
      (client p o t).any fun c =>
        (t.opening p).any fun s =>
          (execute s (t.timeline c)).any fun last => decide (t.accept c last)

structure Execution (p : Program) (o : Origin) (t : Process)
    (c : Client) (s last : Machine) : Prop where
  started : activate p = some o
  checked : syncCheck p o = true
  resumed : Advanced p.setup o t
  observed : client p o t = some c
  opened : t.opening p = some s
  ran : Runs s (t.timeline c) last
  accepted : t.accept c last

def Program.Passes (p : Program) : Prop :=
  ∃ o t c s last, Execution p o t c s last

private theorem any_true {α : Type} (a : Option α) (f : α → Bool) :
    a.any f = true ↔ ∃ x, a = some x ∧ f x = true := by
  cases a with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | some x =>
    constructor
    · intro h; exact ⟨x,rfl,h⟩
    · rintro ⟨_,h,q⟩; cases h; exact q

theorem Program.check_iff (p : Program) : p.check = true ↔ p.Passes := by
  rw [Program.check,any_true]
  constructor
  · rintro ⟨o,start,left⟩
    obtain ⟨sync,continued⟩ := (Bool.and_eq_true _ _).mp left
    obtain ⟨t,advanceStep,observed⟩ := (any_true _ _).mp continued
    obtain ⟨c,clientStep,booted⟩ := (any_true _ _).mp observed
    obtain ⟨s,openStep,ran⟩ := (any_true _ _).mp booted
    obtain ⟨u,finished,h⟩ := (any_true _ _).mp ran
    exact ⟨o,t,c,s,u,start,sync,advanced_iff.mp advanceStep,clientStep,openStep,
      execute_iff.mp finished,of_decide_eq_true h⟩
  · rintro ⟨o,t,c,s,u,h⟩
    refine ⟨o,h.started,(Bool.and_eq_true _ _).mpr ⟨h.checked,?_⟩⟩
    refine (any_true _ _).mpr ⟨t,advanced_iff.mpr h.resumed,?_⟩
    refine (any_true _ _).mpr ⟨c,h.observed,?_⟩
    refine (any_true _ _).mpr ⟨s,h.opened,?_⟩
    exact (any_true _ _).mpr ⟨u,execute_iff.mpr h.ran,decide_eq_true h.accepted⟩

variable {p : Program} {o : Origin} {t : Process} {c : Client} {s u : Machine}

theorem Execution.finished (h : Execution p o t c s u) : Finished t.delay t.answer c.route u := by
  apply schedule_unique _ h.ran
  rw [client_handler h.observed]
  exact h.opened

theorem Execution.matched (h : Execution p o t c s u) : Matches p.observer t := by
  have ok := h.accepted.2
  rw [Process.timeline,one_report] at ok
  exact (client_accepts h.observed).mp (List.cons.inj ok).1

theorem operational_iff (start : activate p = some o) (run : advance p.setup o = some t) :
    p.Passes ↔ syncCheck p o = true ∧ Matches p.observer t := by
  constructor
  · rintro ⟨_,_,_,_,_,h⟩
    cases Option.some.inj (h.started.symm.trans start)
    cases Option.some.inj ((advanced_iff.mpr h.resumed).symm.trans run)
    exact ⟨h.checked,h.matched⟩
  · rintro ⟨sync,matched⟩
    let c := decision p.observer t
    have obs : client p o t = some c := client_result p o t
    obtain ⟨s,last,init,runs,finished⟩ := schedule_total t.delay t.answer c.route
    rw [client_handler obs] at init
    refine ⟨o,t,c,s,last,start,sync,advanced_iff.mp run,obs,init,runs,finished.1,?_⟩
    rw [Process.timeline,one_report,(client_accepts obs).mpr matched]

theorem fails_iff (start : activate p = some o) (run : advance p.setup o = some t) :
    p.check = false ↔ ¬ (syncCheck p o = true ∧ Matches p.observer t) := by
  rw [← operational_iff start run,← p.check_iff]
  cases p.check <;> decide

end JsProof.Test262.AsyncDelegate
