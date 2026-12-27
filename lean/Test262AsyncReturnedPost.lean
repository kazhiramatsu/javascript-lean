import Test262AsyncReturnedExpected

/-!
The two independent assertions constrain the returned scalar and the count. Every success has the exact job schedule, a single passing $DONE report, no unhandled rejections and no pending promises. A failed check yields a concrete completed execution as well.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Values
open PromiseMethod (Job)

theorem judged (c : Client) (v : Datum) (n : Nat) :
    c.judge (.scalar v) n = .passed ↔
    v = c.expected ∧ Datum.number (Number.ofNat n) = c.count := by
  have first : (Async.Value.scalar v).same (.scalar c.expected) = true ↔ v = c.expected := by
    rw [Async.Value.same_iff,Async.Value.scalar.injEq]
  have second : (PromiseMethod.number n).same (.scalar c.count) = true ↔
      Datum.number (Number.ofNat n) = c.count := by
    rw [Async.Value.same_iff,PromiseMethod.number,Async.Value.scalar.injEq]
  rw [← first,← second,Client.judge]
  cases (Async.Value.scalar v).same (.scalar c.expected) <;>
    cases (PromiseMethod.number n).same (.scalar c.count) <;> decide

theorem Program.iff (p : Program) :
    p.Passes ↔ p.head.allowed p.bound = true ∧ p.code.result p.arg = p.expected ∧
      Datum.number (Number.ofNat 1) = p.count := by
  rw [← p.check_iff,check,Bool.and_eq_true,decide_eq_true_eq,decision,judged]
  rfl

structure Evidence (p : Program) (c : Client) (js : List Job) (s : State) : Prop where
  execution : p.Execution c js s
  dispatch : p.head.dispatch p.bound p.arg = some (.normal p.arg)
  invoked : p.closure.invoke = .scalar p.expected
  result : p.code.result p.arg = p.expected
  count : Datum.number (Number.ofNat 1) = p.count
  order : js = history p.head.hidden p.expected .passed
  cost : js.length = if p.head.hidden then 7 else 5
  delivered : Delivery s p.expected p.head.hidden .passed
  settled : ∀ id < s.world.tasks.fresh, ∃ r, s.world.tasks.lookup id = some (.settled r)
  once : ∀ token, PromiseMethod.wins token s.world.trace ≤ 1

theorem Program.evidence {p : Program} (ok : p.Passes) :
    ∃ c js s, Evidence p c js s := by
  obtain ⟨allow,resultEq,count⟩ := p.iff.mp ok
  have success : p.decision = .passed := (judged p.route p.value 1).mpr ⟨resultEq,count⟩
  obtain ⟨s,run,post⟩ := p.total
  have output : p.value = p.expected := resultEq
  have postcondition : Delivery s p.expected p.head.hidden .passed := by
    rw [Post,allow,success,output] at post
    exact post
  refine ⟨_,_,s,run,?_,?_,resultEq,count,?_,?_,postcondition,settled_all postcondition.settled,
    run.2.atMostOnce⟩
  · rw [Head.dispatched,allow]; rfl
  · rw [p.returned,resultEq]
  · rw [jobs,allow,success,output]; rfl
  · rw [jobs,allow]
    cases p.head.hidden <;> rfl

theorem Program.refuted {p : Program} (bad : p.check = false) :
    ¬ p.Passes ∧ ∃ c js s, p.Execution c js s ∧ p.Post s ∧ s.world.verdict ≠ .complete := by
  obtain ⟨s,run,post⟩ := p.total
  exact ⟨fun h => Bool.false_ne_true (bad.symm.trans (p.check_iff.mpr h)),
    _,_,s,run,post,fun h => Bool.false_ne_true (bad.symm.trans ((verdict post).mpr h))⟩

end JsProof.Test262.AsyncReturned
