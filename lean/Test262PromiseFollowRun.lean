import Test262PromiseFollowObserve

/-!
Static scripts in this profile require both modes. Exact postconditions include the constructor checkpoint, selected callback, argument, synchronous exception, counter, pending ledger and all final checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFollow
structure Success (strict : Bool) (p : Program) (o : Outcome) : Prop where
  steps : Runs strict p.start {} 0 p.factory p.method o
  claims : p.accepts strict o = true

variable {strict : Bool} {p : Program} {o : Outcome}

theorem verify_iff : p.verify strict = true ↔ ∃ o, Success strict p o := by
  constructor
  · intro ok
    unfold Program.verify at ok
    cases eq : p.eval strict <;> rw [eq] at ok
    · cases ok
    · exact ⟨_,run_iff.mp eq,ok⟩
  · rintro ⟨o,steps,claims⟩
    rw [Program.verify,Program.eval,run_iff.mpr steps]
    exact claims

theorem check_iff : check p = true ↔ ∀ strict, ∃ o, Success strict p o := by
  rw [check,Bool.and_eq_true,verify_iff,verify_iff]
  exact ⟨fun pair => fun | false => pair.1 | true => pair.2,fun all => ⟨all false,all true⟩⟩

structure Post (strict : Bool) (p : Program) (o : Outcome) : Prop where
  before : ∀ n, p.factory.beforeCheck = some n → 0 = n
  called : o.call.site = p.method ∧ o.call.arguments = [p.start.argument]
  chosen : o.call.body = p.factory.callbacks.select p.method
  caught : p.catches = true ↔ p.factory.callbacks.select p.method = .fail
  count : o.result.count = if (p.factory.callbacks.select p.method).ticks then 1 else 0
  memory : o.result.memory = o.constructor.memory
  noJobs : o.result.memory.tasks.queue = []
  handled : o.result.memory.tasks.unhandled = []
  after : ∀ c ∈ p.checks, c.holds strict p.start o.result = true

theorem empty {α : Type} (xs : List α) (ok : xs.isEmpty = true) : xs = [] := by
  cases xs <;> first | rfl | cases ok

theorem Success.post (done : Success strict p o) : Post strict p o := by
  have ok := done.claims
  rw [Program.accepts,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_,status⟩,after⟩,queue⟩,unhandled⟩ := ok
  obtain ⟨site,args,chosen,_⟩ := done.steps.dispatch
  have catchEq := successful_call done.steps.called status
  have ticks := done.steps.called.effects.1
  rw [chosen] at catchEq ticks
  exact ⟨done.steps.provided.before,⟨site,args⟩,chosen,catchEq,ticks,done.steps.called.ledger,
    empty _ queue,empty _ unhandled,accepted_checks _ after⟩

theorem Success.unique {other : Outcome} (a : Success strict p o) (b : Success strict p other) :
    o = other := a.steps.unique b.steps

end JsProof.Test262.PromiseFollow
