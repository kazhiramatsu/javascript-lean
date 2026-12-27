import Test262AsyncPromiseDispatchQueue

/-!
Invert FIFO removals into element reactions and the observer tail.
All synchronous counter effects precede the first job. No element job
can run the source observer or emit a host notice. Even for an early
winner, all other already queued item jobs precede the first listener.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseDispatch
open AsyncPromiseIter (Batch Ledger Phase bindSome guardSome Verdict)

theorem Runs.append {f counts b before after last}
    (ok : Runs f counts b (before ++ after) last) :
    ∃ mid, Runs f counts b before mid ∧ Runs f counts mid after last := by
  induction before generalizing b with
  | nil => exact ⟨b,.done,ok⟩
  | cons p ps ih =>
    cases ok with
    | next step rest =>
      obtain ⟨mid,pre,suffix⟩ := ih rest
      exact ⟨mid,.next step pre,suffix⟩

theorem inspected {f counts b next} (step : advance f counts b .inspect = some next) :
    ∃ r, b.batch.inspected = none ∧ b.batch.verdict = none ∧ next.batch.inspected = some r ∧
      next.batch.verdict = some (f.decision counts b.seen r) ∧ next.seen = b.seen := by
  obtain ⟨task,payload,tail,_,tag,ok⟩ := advance_fifo step
  cases task <;> cases tag
  change (b.shift tail).inspect f counts payload = some next at ok
  unfold Loop.inspect at ok
  obtain ⟨enabled,ok⟩ := guardSome ok
  obtain ⟨before,ready⟩ := Bool.and_eq_true_iff.mp enabled
  obtain ⟨⟨_,_⟩,_,ok⟩ := bindSome ok
  obtain ⟨_,_,back⟩ := bindSome ok
  cases back
  exact ⟨payload,Option.isNone_iff_eq_none.mp before,
    Option.isNone_iff_eq_none.mp ready,rfl,rfl,rfl⟩

theorem reported {f counts b next} (step : advance f counts b .report = some next) :
    next.batch.inspected = b.batch.inspected ∧ next.batch.verdict = b.batch.verdict ∧
    next.seen = b.seen ∧ ∃ x, next.batch.notices = b.batch.notices ++ [x] := by
  obtain ⟨task,payload,tail,_,tag,ok⟩ := advance_fifo step
  cases task <;> cases tag
  change (b.shift tail).report payload = some next at ok
  unfold Loop.report at ok
  obtain ⟨notice,_,ok⟩ := bindSome ok
  obtain ⟨_,_,back⟩ := bindSome ok
  cases back
  exact ⟨rfl,rfl,rfl,notice,rfl⟩

theorem item_step {f counts b next i} (step : advance f counts b (.item i) = some next) :
    b.seen.length = i ∧ next.batch.inspected = b.batch.inspected ∧
    next.batch.verdict = b.batch.verdict ∧ next.batch.notices = b.batch.notices ∧
    ∃ v, next.seen = b.seen ++ [v] := by
  obtain ⟨task,payload,tail,_,tag,ok⟩ := advance_fifo step
  cases task <;> cases tag
  rename_i n discard _head
  change (b.shift tail).put f.operation i n discard payload = some next at ok
  unfold Loop.put at ok
  obtain ⟨checked,ok⟩ := guardSome ok
  obtain ⟨_,_,ok⟩ := bindSome ok
  obtain ⟨_,_,done⟩ := bindSome ok
  cases done
  exact ⟨Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp checked).1,
    rfl,rfl,rfl,payload,rfl⟩

theorem Runs.items {f counts b last} {ids : List Nat}
    (steps : Runs f counts b (ids.map Phase.item) last) :
    last.batch.inspected = b.batch.inspected ∧ last.batch.verdict = b.batch.verdict ∧ last.batch.notices = b.batch.notices ∧
      last.seen.length = b.seen.length + ids.length := by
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

theorem Runs.finish_tail {f counts b last} (route : Route)
    (ran : Runs f counts b route.tail last) :
    ∃ r, last.batch.inspected = some r ∧
      last.batch.verdict = some (f.decision counts b.seen r) ∧ last.seen = b.seen := by
  cases route with
  | inlineReport =>
    cases ran with
    | next step tail =>
      cases tail
      obtain ⟨r,_,_,final⟩ := inspected step
      exact ⟨r,final⟩
  | aggregate | fulfilled =>
    cases ran with
    | next step tail =>
      cases tail with
      | next report more =>
        cases more
        obtain ⟨r,_,_,seen,verdict,items⟩ := inspected step
        obtain ⟨seen',verdict',items',_⟩ := reported report
        exact ⟨r,seen'.trans seen,verdict'.trans verdict,items'.trans items⟩

theorem Runs.observed {f counts b last} {indices : List Nat}
    (ran : Runs f counts b (indices.map Phase.item ++ f.route.tail) last)
    (done : last.batch.complete = true) :
    ∃ middle r errors,
      Runs f counts b (indices.map Phase.item) middle ∧
      middle.batch.notices = b.batch.notices ∧ middle.batch.inspected = b.batch.inspected ∧
      middle.seen.length = b.seen.length + indices.length ∧
      Runs f counts middle f.route.tail last ∧ last.seen = middle.seen ∧
      last.batch.inspected = some r ∧ f.route.observer last.seen r = some errors ∧
      ∀ a ∈ f.checks, a.holds f.setup counts errors = true := by
  obtain ⟨mid,items,listener⟩ := ran.append
  obtain ⟨before,_,silent,count⟩ := items.items
  obtain ⟨r,inspectedEq,verdictEq,same⟩ := listener.finish_tail f.route
  have selected := Option.some.inj (verdictEq.symm.trans (Batch.complete_post done).2.2.1)
  rw [← same] at selected
  obtain ⟨errors,arm,valid⟩ := (f.decision_iff _ _ _).mp selected
  exact ⟨mid,r,errors,items,silent,before,count,listener,same,inspectedEq,arm,valid⟩

end JsProof.Test262.AsyncPromiseDispatch
