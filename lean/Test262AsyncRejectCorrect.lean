import Test262AsyncRejectTotal

/-!
The executable judgment runs both activation and the FIFO. Its declarative
counterpart also retains the inductive proof of rejection propagation.
Unlike a generic fragments checker, every program built by this grammar
has a complete schedule. A failure therefore witnesses a bad assertion.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncReject
open AsyncDelegate (Frame Client Machine Runs execute execute_iff Assertion clean)

def acceptable (p : Program) (c : Client) (t : Machine) : Prop :=
  clean t ∧ (plan p.source p.listener (retry c)).filterMap (report p.listener) = [Async.undef]

instance (p : Program) (c : Client) (t : Machine) : Decidable (acceptable p c t) := by
  unfold acceptable
  infer_instance

def Program.check (p : Program) : Bool :=
  (running p).any fun f =>
    sync p f &&
    (client p f).any fun c =>
      (launch p.source reason).any fun s =>
        (execute s (plan p.source p.listener (retry c))).any fun t => decide (acceptable p c t)

structure Execution (p : Program) (f : Frame) (c : Client) (s t : Machine) : Prop where
  entered : running p = some f
  syncOK : sync p f = true
  forwarded : Cascade (.rejected reason) p.source.links (jobs p.source.links reason)
    (events p.source.links reason) (.rejected reason)
  observed : client p f = some c
  started : launch p.source reason = some s
  ran : Runs s (plan p.source p.listener (retry c)) t
  delivered : acceptable p c t

def Program.Passes (p : Program) : Prop := ∃ f c s t, Execution p f c s t

def Program.Contract (p : Program) : Prop :=
  (Assertion.counter 1 p.expectedCount).holds = true ∧ p.expected = .reason

theorem Program.check_contract (p : Program) : p.check = true ↔ p.Contract := by
  obtain ⟨s,t,launched,ran,done⟩ := total p.source p.listener (retry (observed p.expected))
  rw [Program.check,started,Option.any_some,result,Option.any_some,launched,Option.any_some,
    execute_iff.mpr ran,Option.any_some,Bool.and_eq_true,decide_eq_true_eq]
  rw [acceptable,sync_iff,complete_iff done,comparison]
  rfl

variable {p : Program} {f : Frame} {c : Client} {s t : Machine}

theorem Execution.final (h : Execution p f c s t) :
    Finished p.source p.listener (retry c) t := unique h.started h.ran

theorem Execution.passed (h : Execution p f c s t) :
    f = active p ∧ p.Contract ∧ retry c = true := by
  have entered := h.entered
  rw [AsyncReject.started] at entered
  cases entered
  have ok := (complete_iff h.final).mp h.delivered
  refine ⟨rfl,⟨(sync_iff p).mp h.syncOK,?_⟩,ok⟩
  have measured := h.observed
  rw [result] at measured
  cases measured
  exact (comparison _).mp ok

theorem Program.passes_iff (p : Program) : p.Passes ↔ p.Contract := by
  constructor
  · rintro ⟨_,_,_,_,h⟩; exact h.passed.2.1
  · intro h
    have good := (comparison _).mpr h.2
    obtain ⟨s,t,launched,ran,done⟩ := total p.source p.listener (retry (observed p.expected))
    exact ⟨active p,observed p.expected,s,t,started p,(sync_iff p).mpr h.1,
      cascade _ _,result _ _,launched,ran,(complete_iff done).mpr good⟩

theorem Program.check_iff (p : Program) : p.check = true ↔ p.Passes :=
  p.check_contract.trans p.passes_iff.symm

theorem Program.refuted (p : Program) : p.check = false ↔ ¬ p.Contract := by
  rw [← p.check_contract]
  cases p.check <;> decide

end JsProof.Test262.AsyncReject
