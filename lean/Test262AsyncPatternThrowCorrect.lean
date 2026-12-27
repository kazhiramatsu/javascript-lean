import Test262AsyncPatternThrowRead
import Test262AsyncPatternThrowBridge

/-! The checker validates both the specific failing transition and all
    following reads. It declines argument failures before the call, normal
    generator creation, unresolved semantics, and latent inner iterators. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncPatternThrow

def Program.check (p : Program) : Bool :=
  (interrupted p).any (observe p)

def Program.Passes (p : Program) : Prop :=
  ∃ t, Execution p t

theorem Program.check_iff (p : Program) : p.check = true ↔ p.Passes := by
  rw [Program.check]
  constructor
  · cases seen : interrupted p with
    | none => intro bad; cases bad
    | some t =>
      rw [Option.any_some,observe_iff]
      exact fun observations => ⟨t,interrupted_iff.mp seen,observations⟩
  · rintro ⟨t,run⟩
    rw [interrupted_iff.mpr run.halted,Option.any_some]
    exact observe_iff.mpr run.observations

theorem Program.without_throw {p : Program} (absent : interrupted p = none) :
    p.check = false := by rw [Program.check,absent] <;> rfl

theorem Program.refuted {p : Program} {t : Store} (stopped : Stopped p t)
    (failed : p.check = false) : ¬ Observations p t := by
  intro obs
  exact Bool.false_ne_true (failed.symm.trans (p.check_iff.mpr ⟨t,stopped,obs⟩))

theorem Program.created {p : Program} {v : Val} {s t : Store} (pre : Prepared p v s)
    (bound : (Destructuring.bindValue p.pattern v).run s = some (.ok (),t)) :
    p.check = false := by
  cases verdict : p.check with
  | false => rfl
  | true =>
    obtain ⟨_,accepted⟩ := p.check_iff.mp verdict
    exact False.elim (accepted.halted.no_generator pre _ (suspended bound))

structure Post (p : Program) (t : Store) : Prop where
  execution : Execution p t
  lookup : AsyncParams.select p.form.model p.signature = some (.object 4)
  length : AsyncParams.length p.form.model p.signature = some (AsyncParams.number p.arity)
  thrown : ∀ v s, Prepared p v s → (callBody p v).run s = some (.error p.expected,t)
  neverReturned : ∀ v s, Prepared p v s → ∀ u, (callBody p v).run s ≠ some (.ok (),u)
  sameError : Destructuring.Execution false p.call (finalState p t)
  idle : ∀ x, p.again = some x → ∀ n, Destructuring.Sequence (Destructuring.test false)
    (outer t) (List.replicate n (.advance x)) (outer t)
  reads : ∀ item ∈ p.checks, Destructuring.global t item.1 = some (.num item.2)
  globals : (finalState p t).globals = t.globals
  heap : (finalState p t).heap = t.heap
  locals : (finalState p t).locals = []
  checks : (finalState p t).checks = t.checks + (p.checks.length+1)
  history : (finalState p t).history =
    List.replicate (p.checks.length+1) .asserted ++ t.history

theorem effects {p : Program} {t : Store} (h : Execution p t) : Post p t := by
  obtain ⟨g,heap,l,c,r⟩ := observed_state p t
  refine ⟨h,selected p,length p,fun _ _ => h.halted.exact,fun _ _ => h.halted.no_generator,
    h.shared,?_,h.observations.values,g,heap,l,c,r⟩
  intro x again
  have done : Completed (outer t) x := h.observations.closed x again
  exact done.repeat rfl

theorem Execution.complete {p : Program} {t : Store} (h : Execution p t) :
    p.check = true := p.check_iff.mpr ⟨t,h⟩

end JsProof.Test262.AsyncPatternThrow
