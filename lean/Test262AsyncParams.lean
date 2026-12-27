import Test262AsyncParamsCorrect
import Test262AsyncParamThrow

/-! One parameter-instantiation relation supports two disjoint harnesses.
    The call itself can throw only for generators in this fragment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncParams
open AsyncDelegate (Step Stored Machine)

theorem modes_disjoint {ts : Tokens} {p : Program} {q : AsyncParamThrow.Program}
    (a : parse ts = some p) (b : AsyncParamThrow.parse ts = some q) : False := by
  obtain ⟨ra,yes,_⟩ := source a
  obtain ⟨rb,_,_,no⟩ := AsyncParamThrow.source b
  have eq := Option.some.inj (ra.symm.trans rb)
  rw [eq] at yes
  exact Bool.false_ne_true (no.symm.trans yes)

variable {p : Program} {e : Evaluation} {l : Listener} {n : Native} {s t : Machine}

theorem Execution.describes (h : Execution p e l n s t) : l.describes n :=
  ((delivered_iff _ _ _).mp h.notified).1

theorem Execution.fulfilled (h : Execution p e l n s t) (obs : p.observation = .resolve) :
    n = .success p.form.generator ∧ e.bound.fault = none ∧
    (p.stage e.bound).entered = true ∧ p.expectedCount = 1 ∧
    ∀ x ∈ p.definition.checks, ∃ c, compare p.globals p.definition.names e.bound.world x = .ok c ∧
      c.actual = c.expected := by
  have sub := h.sub
  rw [obs] at sub
  cases sub
  obtain ⟨g,result⟩ := h.describes
  obtain ⟨ready,gen,entry,called,body⟩ := success_body (h.returned.trans
    (congrArg Completion.promise result))
  refine ⟨?_,ready,entry,h.common.checked.1.symm.trans called,(executeBody_iff _ _ _ _).mp body⟩
  rw [gen,result]

theorem Execution.rejected (h : Execution p e l n s t) {f : Fault}
    (obs : p.observation = .reject f) :
    completed p e = .promise (.rejection f) ∧
    (p.form.generator = false → p.definition.checks = [] →
      e.bound.fault = some f ∧ (p.stage e.bound).entered = false ∧ p.expectedCount = 0) := by
  have sub := h.sub
  rw [obs] at sub
  cases sub
  have result : n = .rejection f := h.describes
  have promise := h.returned.trans (congrArg Completion.promise result)
  refine ⟨promise,fun gen simple => ?_⟩
  have failed := (rejected_without_body gen simple f).mp promise
  obtain ⟨_,skipped,count⟩ := abrupt (p := p) failed
  exact ⟨failed,skipped,h.common.checked.1.symm.trans count⟩

structure Post (p : Program) (e : Evaluation) (l : Listener) (n : Native)
    (s t : Machine) : Prop where
  execution : Execution p e l n s t
  assertions : p.Contract e
  accurate : l.describes n
  fifo : ∃ added, (plan n l true).filterMap Step.job = s.tasks.queue ++ added ∧
    Async.Change s.tasks t.tasks added
  complete : Stored t.tasks 0 (receipts n l true)
  once : (plan n l true).filterMap notification = [Async.undef]

theorem effects (h : Execution p e l n s t) : Post p e l n s t := by
  obtain ⟨ok,count⟩ := (delivered_iff _ _ _).mp h.notified
  have fifo := h.ran.fifo h.drained.2.1
  have complete := (unique h.opened h.ran).settled
  have once := h.notified
  rw [count] at fifo complete once
  exact ⟨h,⟨h.common.checked,l,n,h.sub,h.returned,ok⟩,ok,fifo,complete,once⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes

theorem pass {src header body : String} {tokens : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok tokens) (parsed : parse tokens = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨tokens,p,lexedWith lexAll bind comment tokenized strict,parsed,
    (Program.check_iff (source parsed).2.2).mp checked⟩

theorem Pass.effects {strict : Bool} {raw : String} (h : Pass strict raw) :
    ∃ ts p e l n s t, LexedWith lexAll strict raw ts ∧ parse ts = some p ∧
      p.isAsync = true ∧ Post p e l n s t := by
  obtain ⟨ts,p,lex,parsed,e,l,n,s,t,run⟩ := h
  exact ⟨ts,p,e,l,n,s,t,lex,parsed,(source parsed).2.1,AsyncParams.effects run⟩

end JsProof.Test262.AsyncParams
