import Test262AsyncDelegateRead
import Test262AsyncDelegateCorrect
import Test262AsyncDelegateRetention

/-!
A successful raw-source certificate fixes the effective script, its
fully consumed program, the invocation, the request result, observable
effects and all promise receipts. Rejection observers make a second
request on the completed generator. A successful value observer leaves
the generator suspended at its first yield.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate

def Observed (o : Origin) (t : Process) (c : Client) : Observer → Prop
  | .reject kind calls =>
    t.answer = .failed kind.error ∧ CountMatches calls t.final.extra.calls ∧
    c.route = .retry ∧ c.second = secondChecks completeCell ∧
    (statusAfter o t).status = .completed ∧
    nextCompleted (statusAfter o t) = some (completeCell,statusAfter o t)
  | .yieldValue m =>
    t.answer = .yielded (Values.Number.ofNat m) ∧ c.route = .success ∧
    c.second = [] ∧ (statusAfter o t).status = .suspendedYield

theorem Execution.observations {p : Program} {o : Origin} {t : Process}
    {c : Client} {s last : Machine} (h : Execution p o t c s last) :
    Observed o t c p.observer := by
  have matched := h.matched
  have obs := h.observed
  rw [client_result] at obs
  cases obs
  unfold Matches at matched
  unfold decision
  cases observer : p.observer <;> cases answer : t.answer
  all_goals rw [observer,answer] at matched
  · obtain ⟨err,count⟩ := (rejection_iff _ _ _ _).mp matched
    dsimp only
    rw [ite_eq_left matched]
    exact ⟨answer.trans (congrArg Answer.failed err),count,rfl,rfl,
      by rw [statusAfter,answer]; rfl,second_unchanged answer⟩
  · cases matched
  · cases matched
  · have value := (fulfillment_iff _ _).mp matched
    dsimp only
    rw [ite_eq_left matched]
    exact ⟨answer.trans (congrArg Answer.yielded value),rfl,rfl,by rw [statusAfter,answer]; rfl⟩

structure Post (p : Program) (o : Origin) (t : Process)
    (c : Client) (s last : Machine) : Prop where
  execution : Execution p o t c s last
  invocation : o.running = ⟨p.form.selection,1,.executing⟩
  synchronous : start p.setup = some (o.mode,o.sync)
  retained : Retained p.setup o t
  hidden : recheck p.form o.running.selected.checked = true
  answers : Observed o t c p.observer
  called : (t.timeline c).filterMap Step.notification = [Async.undef]
  settled : Stored last.tasks 0 (receipts t.delay t.answer c.route)
  complete : ∀ i, i < last.tasks.fresh → ∃ v, last.tasks.lookup i = some (.settled v)
  drained : clean last
  fifo : ∃ added, (t.timeline c).filterMap Step.job = s.tasks.queue ++ added ∧
    Async.Change s.tasks last.tasks added

theorem effects {p : Program} {o : Origin} {t : Process}
    {c : Client} {s last : Machine} (h : Execution p o t c s last) :
    Post p o t c s last := by
  obtain ⟨invoked,started,safe⟩ := activation h.started
  obtain ⟨cleaned,all⟩ := h.finished
  exact ⟨h,invoked,started,h.resumed.retained started,safe,h.observations,h.accepted.2,all,
    fun i => all.all i (Nat.zero_le _),cleaned,h.ran.fifo cleaned.2.1⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes

theorem pass {src header body : String} {tokens : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok tokens) (parsed : parse tokens = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨tokens,p,lexedWith lexAll bind comment tokenized strict,parsed,p.check_iff.mp checked⟩

theorem Pass.effects {strict : Bool} {source : String} (h : Pass strict source) :
    ∃ ts p o t c s last, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      Post p o t c s last := by
  obtain ⟨ts,p,lex,read,o,t,c,s,last,run⟩ := h
  exact ⟨ts,p,o,t,c,s,last,lex,read,AsyncDelegate.effects run⟩

end JsProof.Test262.AsyncDelegate
