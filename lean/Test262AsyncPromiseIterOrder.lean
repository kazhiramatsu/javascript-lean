import Test262AsyncPromiseIterEffects
import Test262AsyncPromiseIterEarly

/-!
Inversion of the reaction machine. Job phases and callback observations
are recovered from actual FIFO removals, including the state seen when
the first handler runs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseIter
open Values

theorem Runs.append {f log b before after last}
    (ok : Runs f log b (before ++ after) last) :
    ∃ mid, Runs f log b before mid ∧ Runs f log mid after last := by
  induction before generalizing b with
  | nil => exact ⟨b,.done,ok⟩
  | cons p ps ih =>
    cases ok with
    | next step rest =>
      obtain ⟨mid,pre,suffix⟩ := ih rest
      exact ⟨mid,.next step pre,suffix⟩

theorem inspected {f log b next} (step : advance f log b .inspect = some next) :
    ∃ r v, b.inspected = none ∧ b.verdict = none ∧ next.inspected = some r ∧
      next.verdict = some v ∧ next.received = b.received ∧
      (f.callback r).evaluate log b.received r = some v := by
  obtain ⟨task,payload,tail,_,tag,ok⟩ := advance_fifo step
  cases task <;> cases tag
  change (b.shift tail).check f log payload = some next at ok
  unfold Batch.check at ok
  obtain ⟨enabled,ok⟩ := guardSome ok
  obtain ⟨before,ready⟩ := Bool.and_eq_true_iff.mp enabled
  obtain ⟨result,chosen,ok⟩ := bindSome ok
  obtain ⟨s,_,back⟩ := bindSome ok
  cases back
  exact ⟨payload,result,Option.isNone_iff_eq_none.mp before,
    Option.isNone_iff_eq_none.mp ready,rfl,rfl,rfl,chosen⟩

theorem reported {f log b next} (step : advance f log b .report = some next) :
    next.inspected = b.inspected ∧ next.verdict = b.verdict ∧
    next.received = b.received ∧ ∃ x, next.notices = b.notices ++ [x] := by
  obtain ⟨task,payload,tail,_,tag,ok⟩ := advance_fifo step
  cases task <;> cases tag
  change (b.shift tail).finish payload = some next at ok
  unfold Batch.finish at ok
  obtain ⟨_,ok⟩ := guardSome ok
  obtain ⟨s,_,back⟩ := bindSome ok
  cases back
  exact ⟨rfl,rfl,rfl,payload == undef,rfl⟩

theorem item_step {f log b next i} (step : advance f log b (.item i) = some next) :
    b.received.length = i ∧ next.inspected = b.inspected ∧
    next.verdict = b.verdict ∧ next.notices = b.notices ∧
    ∃ v, next.received = b.received ++ [v] := by
  obtain ⟨task,payload,tail,_,tag,ok⟩ := advance_fifo step
  cases task <;> cases tag
  rename_i n discard _head
  cases payload with
  | rejected => cases ok
  | fulfilled v =>
    cases v with
    | scalar x =>
      cases x with
      | text units =>
        change (b.shift tail).put f.op i n discard units = some next at ok
        unfold Batch.put at ok
        obtain ⟨checked,ok⟩ := guardSome ok
        obtain ⟨s,_,ok⟩ := bindSome ok
        obtain ⟨endState,_,done⟩ := bindSome ok
        cases done
        exact ⟨Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp checked).1,
          rfl,rfl,rfl,units,rfl⟩
      | _ => cases ok
    | _ => cases ok

theorem Runs.items {f log b last} {ids : List Nat}
    (steps : Runs f log b (ids.map Phase.item) last) :
    last.inspected = b.inspected ∧ last.verdict = b.verdict ∧ last.notices = b.notices ∧
      last.received.length = b.received.length + ids.length := by
  induction ids generalizing b with
  | nil => cases steps; exact ⟨rfl,rfl,rfl,rfl⟩
  | cons i rest ih =>
    rw [List.map_cons] at steps
    cases steps with
    | next step tail =>
      obtain ⟨_,r,v,c,x,put⟩ := item_step step
      obtain ⟨r',v',c',count⟩ := ih tail
      refine ⟨r'.trans r,v'.trans v,c'.trans c,?_⟩
      rw [count,put,List.length_append,List.length_singleton,List.length_cons,Nat.add_right_comm,Nat.add_assoc]

theorem Batch.complete_post {b : Batch} (done : b.complete = true) :
    b.ledger.queue = [] ∧ b.ledger.unhandled = [] ∧
    b.verdict = some .verified ∧ b.notices = [true] := by
  simp only [Batch.complete,Batch.quiet,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at done
  obtain ⟨⟨⟨⟨⟨queued,handled⟩,_⟩,_⟩,checked⟩,host⟩ := done
  exact ⟨queued,handled,checked,host⟩

theorem Runs.final_jobs {f log b last}
    (ran : Runs f log b [.inspect,.report] last) (done : last.complete = true) :
    last.received = b.received ∧
    ∃ r, last.inspected = some r ∧
      (f.callback r).evaluate log last.received r = some .verified := by
  cases ran with
  | next check tail =>
    cases tail with
    | next notify endJobs =>
      cases endJobs
      obtain ⟨r,v,_,_,inspectedEq,verdictEq,receivedEq,selected⟩ := inspected check
      obtain ⟨r',v',seen,_⟩ := reported notify
      have proved : some v = some Verdict.verified :=
        verdictEq.symm.trans (v'.symm.trans (Batch.complete_post done).2.2.1)
      cases Option.some.inj proved
      have same := seen.trans receivedEq
      exact ⟨same,r,r'.trans inspectedEq,by rw [same]; exact selected⟩

def Attempt.count (a : Attempt) : Nat :=
  match a.result with
  | .ok xs => xs.length
  | .error _ => 0

theorem active_plan {f : File} {a : Attempt} {first last : Batch}
    (started : f.start a = some first)
    (steps : Runs f a.effects first (plan f.op a.result) last)
    (done : last.complete = true) :
    plan f.op a.result = (List.range a.count).map Phase.item ++ [.inspect,.report] := by
  rw [File.start_eq] at started
  obtain ⟨items,log⟩ := a
  cases items with
  | error => rfl
  | ok xs =>
    cases xs with
    | cons => rfl
    | nil =>
      cases op : f.op with
      | all | allSettled | any => rfl
      | race =>
        rw [op] at started steps
        cases started
        cases steps
        cases done

theorem File.initial {f : File} {a : Attempt} {b} (ok : f.start a = some b) :
    b.received = [] := by
  rw [File.start_eq] at ok
  unfold launch at ok
  obtain ⟨_,_,ok⟩ := bindSome ok
  obtain ⟨_,_,done⟩ := bindSome ok
  cases done
  rfl

/-- The call completes normally before either handler. Every successful
run executes its expected number of item jobs, then the selected callback
and the report, in order. Recover the exact tests applied to the same
payload using the effects at the original completion point. -/
theorem File.Success.post {f : File} {last} (success : f.Success last) :
    ∃ a s, ∃ first : Batch, ∃ r test tests,
      Prepared f.input a ∧ invoke f.op a = some ⟨s,.ok 0⟩ ∧ listen s = some first.ledger ∧
      f.start a = some first ∧ first.inspected = none ∧ first.notices = [] ∧
      Runs f a.effects first ((List.range a.count).map Phase.item ++ [.inspect,.report]) last ∧
      last.received.length = a.count ∧ last.inspected = some r ∧
      f.callback r = .verify test tests ∧
      (∀ t ∈ test :: tests, t.inspect a.effects last.received r = some true) ∧
      last.ledger.queue = [] ∧ last.ledger.unhandled = [] ∧ last.notices = [true] := by
  obtain ⟨⟨a,first,read,started,steps⟩,done⟩ := success
  obtain ⟨s,normal,observed,unused,_,noNotices⟩ := File.returned started
  have order := active_plan started steps done
  rw [order] at steps
  obtain ⟨mid,items,suffix⟩ := steps.append
  obtain ⟨_,_,_,count⟩ := items.items
  obtain ⟨received,r,seen,evaluation⟩ := suffix.final_jobs done
  obtain ⟨test,tests,selected,accepted⟩ := (listener_iff _ _ _ _).mp evaluation
  obtain ⟨empty,handled,_,host⟩ := Batch.complete_post done
  refine ⟨a,s,first,r,test,tests,(prepare_iff _ _).mp read,normal,observed,started,unused,noNotices,
    steps,?_,seen,selected,accepted,empty,handled,host⟩
  rw [received,count,File.initial started,List.length_nil,Nat.zero_add,List.length_range]

end JsProof.Test262.AsyncPromiseIter
