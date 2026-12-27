import Test262AsyncHeadTrace

/-!
The order property retains duplicate element values and the extra pair
of jobs at exhaustion. A successful assertion observes the last element,
or undefined when the array is empty. Sources are limited to numbers for
which equality in binary64 entails equality of the source integers.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncHead
open AsyncEdge (Execution)

def schedule (vs : List Nat) : List Event :=
  vs.flatMap pair ++ [.unwrap none,.resume none,.compare,.done]

theorem count (vs : List Nat) : (schedule vs).length = vs.length * 2 + 4 := by
  have pairs : (vs.flatMap pair).length = vs.length * 2 := by
    induction vs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      rfl
  rw [schedule,List.length_append,pairs]
  rfl

structure Post (p : Program) (s : World) (jobs : List Job) (t : World) : Prop where
  execution : Execution p.driver s jobs t
  writes : t.data.written = p.values
  finalSlot : t.data.slot = p.values.getLast?
  asserted : p.values.getLast? = p.expected
  trace : jobs.map mark = schedule p.values
  notified : t.data.phase = .reported Async.undef
  queue : t.tasks.queue = [] ∧ t.tasks.unhandled = []
  fifo : ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added
  exactFuel : ∀ n, p.driver.run n = some t ↔ p.budget ≤ n

theorem effects {p : Program} {s t : World} {jobs : List Job}
    (safe : p.SafeInput) (h : Execution p.driver s jobs t) : Post p s jobs t := by
  have finished : t.data.phase = .reported Async.undef := of_decide_eq_true h.accepted.1
  obtain ⟨⟨split,slot,ended⟩,history⟩ := h.post (Invariant p) path mark
    (fun _ _ start => started start)
    (fun _ _ _ _ _ step => advanced step)
  rw [Ended,finished] at ended
  obtain ⟨empty,reported⟩ := ended
  rw [empty,List.append_nil] at split
  rw [← split] at slot
  have checked : p.values.getLast? = p.expected := by
    rw [slot,assertion] at reported
    cases result : (AsyncEdge.value p.values.getLast?).same (AsyncEdge.value p.expected) with
    | false => rw [result] at reported; cases reported
    | true => exact (AsyncEdge.same_iff safe.2.1 safe.2.2.1).mp result
  have order : jobs.map mark = schedule p.values := by
    rw [← history,path,finished,← split]
    rfl
  refine ⟨h,split.symm,slot,checked,order,finished,⟨h.steps.empty,h.accepted.2⟩,h.queue,?_⟩
  intro n
  have length := congrArg List.length order
  rw [List.length_map,count] at length
  rw [h.replay,length]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.driver.Passes

theorem pass {src header body : String} {tokens : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok tokens) (parsed : parse tokens = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨tokens,p,lexedWith lexAll bind comment tokenized strict,parsed,
    AsyncEdge.Driver.checked checked⟩

theorem Pass.effects {strict : Bool} {source : String} (h : Pass strict source) :
    ∃ ts p s jobs t, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      Post p s jobs t := by
  obtain ⟨ts,p,lex,read,s,jobs,t,ok⟩ := h
  exact ⟨ts,p,s,jobs,t,lex,read,AsyncHead.effects (parse_safe read) ok⟩

end JsProof.Test262.AsyncHead
