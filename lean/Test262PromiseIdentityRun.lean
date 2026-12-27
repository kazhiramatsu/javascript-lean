import Test262PromiseIdentityHistory

/-!
An unchecked or false source assertion produces neither verdict. The two host gates are disjoint. The negative verdict carries the complete source-level success followed by a concrete rejection on destination 1, a drained queue and an explicit failing clean check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseIdentity
open Values (Datum)

def File.check (f : File) := f.run.any fun o =>
  o.heap.extra.ledger.queue.isEmpty && o.heap.extra.ledger.unhandled.isEmpty

def File.diagnostic (f : File) := f.run.any fun o =>
  o.heap.extra.ledger.queue.isEmpty && !o.heap.extra.ledger.unhandled.isEmpty

structure File.Execution (f : File) (o : Observation) : Prop where
  tested : f.asserted = true
  exactResult : f.predicted = o

theorem File.run_iff {f : File} {o : Observation} : f.run = some o ↔ f.Execution o := by
  rw [exact_run,guarded]
  constructor
  · intro ok
    cases eq : f.asserted <;> rw [eq] at ok
    · cases ok
    · exact ⟨eq,Option.some.inj ok⟩
  · intro done
    rw [ite_eq_left done.tested,done.exactResult]

theorem File.Execution.unique {f : File} {a b} (x : f.Execution a) (y : f.Execution b) : a = b :=
  x.exactResult.symm.trans y.exactResult

theorem File.host (f : File) :
    f.predicted.heap.extra.ledger.queue = [] ∧
    f.predicted.heap.extra.ledger.unhandled = (if f.lateError then [1] else []) := by
  cases f with
  | contexts code =>
    rw [predicted]
    cases latest none code <;> exact ⟨rfl,rfl⟩
  | custom body tests =>
    obtain ⟨_,queue,clean,_⟩ := direct_order body
    exact ⟨queue,clean⟩
  | identity x same =>
    cases x with
    | native => exact ⟨rfl,rfl⟩
    | replacement d => cases d <;> exact ⟨rfl,rfl⟩

theorem File.gates (f : File) :
    f.check = (f.asserted && !f.lateError) ∧ f.diagnostic = (f.asserted && f.lateError) := by
  rw [check,diagnostic,exact_run,guarded]
  cases eq : f.asserted with
  | false => exact ⟨rfl,rfl⟩
  | true =>
    rw [ite_eq_left rfl,Option.any_some,Option.any_some,f.host.1,f.host.2]
    cases f.lateError <;> exact ⟨rfl,rfl⟩

structure File.Success (f : File) (o : Observation) : Prop where
  execution : f.Execution o
  queue : o.heap.extra.ledger.queue = []
  clean : o.heap.extra.ledger.unhandled = []

theorem File.check_iff (f : File) : f.check = true ↔ ∃ o, f.Success o := by
  constructor
  · intro ok
    rw [f.gates.1,Bool.and_eq_true] at ok
    refine ⟨_,⟨ok.1,rfl⟩,f.host.1,?_⟩
    rw [f.host.2]
    cases e : f.lateError
    · rfl
    · rw [e] at ok; cases ok.2
  · rintro ⟨o,done,q,h⟩
    rw [check,run_iff.mpr done,Option.any_some,q,h]
    rfl

theorem File.late {f : File} (seen : f.lateError = true) :
    ∃ x same, f = .identity (.replacement x) same ∧ x ≠ .undef := by
  cases f with
  | contexts | custom => cases seen
  | identity owner same =>
    cases owner with
    | native => cases seen
    | replacement x =>
      refine ⟨x,same,rfl,?_⟩
      intro undef
      subst x
      cases seen

theorem File.diagnostic_reason {f : File} (ok : f.diagnostic = true) :
    ∃ d id, f = .identity (.replacement d) false ∧ d ≠ .undef ∧
      f.Execution (.identity (schedule d) (rejected d)) ∧
      (schedule d).heap.extra.ledger.unhandled = [] ∧
      (rejected d).heap.extra.trace = later ∧
      (rejected d).typeError = some id ∧
      (rejected d).heap.extra.ledger.lookup 1 = some (.settled (.rejected (.object id))) ∧
      (rejected d).heap.extra.ledger.queue = [] ∧
      (rejected d).heap.extra.ledger.unhandled = [1] ∧ f.check = false := by
  rw [f.gates.2,Bool.and_eq_true] at ok
  obtain ⟨d,same,eq,bad⟩ := late ok.2
  have no : f.check = false := by rw [f.gates.1,ok.2,Bool.not_true,Bool.and_false]
  have final : finalState d = rejected d :=
    Option.some.inj ((final_state d).symm.trans (invalid d bad))
  have step := failed_job d bad
  obtain ⟨_,trace,q,note,_,id,reason,_,_,value⟩ := step
  subst f
  cases same
  · exact ⟨d,id,rfl,bad,⟨ok.1,(by rw [predicted,final])⟩,rfl,trace,reason,value,q,note,no⟩
  · cases ok.1

end JsProof.Test262.PromiseIdentity
