import Test262AsyncClassAllQueue

/-!
The last two jobs of the aggregate compare the result list and report.
They cannot repair an earlier discrepancy. Successful completion therefore
establishes the ordered expected array and the exact number of elements.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open Values
open AsyncElements (bindSome guardSome)

theorem compared {expected m next} (ok : advance expected m .compare = some next) :
    m.active.checked = none ∧ next.active.reported = m.active.reported ∧
    next.active.slots = m.active.slots ∧
    (next.active.checked = some true ↔ m.active.slots = expected.map some) := by
  obtain ⟨task,r,rest,head,label,ran⟩ := advance_fifo ok
  cases task <;> cases label
  change (do
    let b ← (m.setJobs rest).active.audit expected r
    return {(m.setJobs rest) with active := b}) = some next at ran
  obtain ⟨b,got,ran⟩ := bindSome ran
  cases ran
  cases r with
  | rejected => cases got
  | fulfilled v =>
    cases v with
    | object id =>
      match id with
      | 0 | 1 | 2 | Nat.succ (Nat.succ (Nat.succ (Nat.succ _))) => cases got
      | 3 =>
        change (m.setJobs rest).active.compare expected = some b at got
        have result := Batch.compare_success got
        unfold Batch.compare at got
        obtain ⟨unused,got⟩ := guardSome got
        obtain ⟨_,_,back⟩ := bindSome got
        cases back
        exact ⟨Option.isNone_iff_eq_none.mp unused,rfl,rfl,result⟩
    | _ => cases got

theorem notified {expected m next} (ok : advance expected m .notify = some next) :
    m.active.reported = none ∧ next.active.checked = m.active.checked ∧
    next.active.slots = m.active.slots := by
  obtain ⟨task,r,rest,head,label,ran⟩ := advance_fifo ok
  cases task <;> cases label
  change (do
    let b ← (m.setJobs rest).active.deliver m.outside.isSome r
    return {(m.setJobs rest) with active := b}) = some next at ran
  obtain ⟨b,got,ran⟩ := bindSome ran
  cases ran
  have delivered : ∃ result, (m.setJobs rest).active.notify m.outside.isSome result = some b := by
    cases r with
    | fulfilled v =>
      cases v with
      | scalar x =>
        cases x with
        | undef => exact ⟨true,got⟩
        | _ => cases got
      | _ => cases got
    | rejected e =>
      cases e with
      | testError n =>
        cases n with
        | zero => exact ⟨false,got⟩
        | succ => cases got
      | _ => cases got
  obtain ⟨_,sent⟩ := delivered
  unfold Batch.notify at sent
  obtain ⟨unused,sent⟩ := guardSome sent
  obtain ⟨_,_,back⟩ := bindSome sent
  cases back
  exact ⟨Option.isNone_iff_eq_none.mp unused,rfl,rfl⟩

theorem resolved {expected m next i} (ok : advance expected m (.resolveElement i) = some next) :
    ∃ v, (m.active.checked = next.active.checked ∧ m.active.reported = next.active.reported ∧
      m.active.heap = next.active.heap) ∧
      ∃ fresh, fill v i m.active.slots = some (fresh,next.active.slots) ∧ next.outside = m.outside := by
  obtain ⟨task,r,rest,head,label,ran⟩ := advance_fifo ok
  cases task <;> cases label
  rename_i k
  change (do
    let b ← (m.setJobs rest).active.collect i k r
    return {(m.setJobs rest) with active := b}) = some next at ran
  obtain ⟨b,got,ran⟩ := bindSome ran
  cases ran
  cases r with
  | rejected => cases got
  | fulfilled value =>
    change (do (m.setJobs rest).active.commit i k (← (m.setJobs rest).active.observe value)) = some b at got
    obtain ⟨v,_,got⟩ := bindSome got
    obtain ⟨⟨fresh,wrote⟩,heap,check,report⟩ := Batch.commit_frame got
    exact ⟨v,⟨check.symm,report.symm,heap.symm⟩,fresh,wrote,rfl⟩

theorem Runs.afterElements {expected m next} {indices : List Nat}
    (ok : Runs expected m (indices.map Phase.resolveElement) next) :
    m.active.checked = next.active.checked ∧ m.active.reported = next.active.reported := by
  induction indices generalizing m with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons i rest ih =>
    rw [List.map_cons] at ok
    cases ok with
    | next step tail =>
      obtain ⟨_,⟨c,r,_⟩,_⟩ := resolved step
      obtain ⟨c',r'⟩ := ih tail
      exact ⟨c.trans c',r.trans r'⟩

theorem last_jobs {expected m last} (ok : Runs expected m [.compare,.notify] last) :
    m.active.checked = none ∧ m.active.reported = none ∧
    (last.active.checked = some true ↔ last.active.slots = expected.map some) := by
  cases ok with
  | next check tail =>
    cases tail with
    | next report done =>
      cases done
      obtain ⟨initial,reportEq,slots,verdict⟩ := compared check
      obtain ⟨notYet,checked,lastSlots⟩ := notified report
      rw [checked,lastSlots,slots]
      exact ⟨initial,reportEq.symm.trans notYet,verdict⟩

theorem Runs.ordered {expected m last kind nested n}
    (ran : Runs expected m (plan kind nested n) last) (ok : last.complete = true) :
    last.active.slots = expected.map some ∧ last.active.reported = some true ∧
    last.active.ledger.queue = [] ∧ last.active.ledger.unhandled = [] := by
  obtain ⟨_,_,endJobs⟩ := ran.append
  obtain ⟨_,_,result⟩ := last_jobs endJobs
  simp only [Machine.complete,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨checked,reported⟩,empty⟩,handled⟩,_⟩,_⟩ := ok
  exact ⟨result.mp checked,reported,empty,handled⟩

end JsProof.Test262.AsyncClassAll

/-!
The nested handler has no effect on the child queue's result slots.
The global completion notification necessarily precedes the child's
comparison. A host that stops at the first print misses this distinction.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncClassAll
open Values
open AsyncElements (bindSome guardSome)

theorem attached {b s m} (ok : attach b s = some m) :
    m.outside = some s ∧ m.active.heap = b.heap ∧ m.active.slots = b.slots ∧
    m.active.checked = b.checked ∧ m.active.reported = b.reported := by
  unfold attach at ok
  cases hs : s.ledger.queue with
  | nil =>
    rw [hs] at ok
    cases test : s.complete <;> simp only [test, Bool.false_eq_true,ite_false,ite_true] at ok
    · cases ok
    · cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons j tail =>
    cases tail with
    | nil =>
      rw [hs] at ok
      cases j; cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    | cons =>
      rw [hs] at ok
      cases j; cases ok

theorem reported {s next : AsyncElements.Queue Batch}
    (ok : AsyncElements.advance (fun _ _ => none) s .report = some next) :
    next.reported = true := by
  obtain ⟨r,_,_,delivered⟩ := AsyncElements.advance_fifo ok
  cases r with
  | rejected => cases delivered
  | fulfilled v =>
    cases v with
    | scalar x =>
      cases x with
      | undef =>
        obtain ⟨_,delivered⟩ := guardSome delivered
        obtain ⟨_,_,result⟩ := bindSome delivered
        cases result
        rfl
      | _ => cases delivered
    | _ => cases delivered

theorem host_report {expected m next}
    (ok : advance expected m (.outer .report) = some next) :
    ∃ s, next.outside = some s ∧ s.reported = true ∧
      next.active.heap = m.active.heap ∧ next.active.slots = m.active.slots ∧
      next.active.checked = m.active.checked ∧ next.active.reported = m.active.reported := by
  obtain ⟨task,r,rest,_,label,ran⟩ := advance_fifo ok
  cases task <;> cases label
  change resume (m.setJobs rest).active m.outside .report r = some next at ran
  unfold resume at ran
  obtain ⟨q,_,ran⟩ := bindSome ran
  cases hs : q.ledger.queue with
  | nil => rw [hs] at ran; cases ran
  | cons j tail =>
    cases tail with
    | cons => rw [hs] at ran; cases j; cases ran
    | nil =>
      rw [hs] at ran
      cases j
      obtain ⟨_,ran⟩ := guardSome ran
      obtain ⟨s,report,done⟩ := bindSome ran
      obtain ⟨outer,heap,slots,check,result⟩ := attached done
      exact ⟨s,outer,reported report,heap,slots,check,result⟩

def beforeReport (kind : Flavor) (n : Nat) : List Phase :=
  match kind with
  | .method =>
    List.replicate n Phase.privateReturn ++ [.outer .thenable] ++
      List.replicate n Phase.publicReturn ++ [.outer .forward] ++
      (List.range n).map Phase.resolveElement
  | .generator =>
    List.replicate n Phase.argument ++ [.outer .thenable] ++
      List.replicate n Phase.unwrap ++ [.outer .forward] ++ List.replicate n Phase.delegate

def unfinished (kind : Flavor) (n : Nat) : List Nat :=
  match kind with
  | .method => []
  | .generator => List.range n

theorem nested_schedule (kind : Flavor) (n : Nat) :
    plan kind true n = beforeReport kind n ++
      .outer .report :: ((unfinished kind n).map Phase.resolveElement ++ [.compare,.notify]) := by
  cases kind <;> simp only [plan,waves,beforeReport,unfinished,between,ite_true,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append]

theorem Runs.host_before_check {expected start last kind n}
    (ran : Runs expected start (plan kind true n) last) :
    ∃ before after s,
      Runs expected start (beforeReport kind n) before ∧
      advance expected before (.outer .report) = some after ∧
      after.outside = some s ∧ s.reported = true ∧
      after.active.checked = none ∧ after.active.reported = none ∧
      Runs expected after ((unfinished kind n).map Phase.resolveElement ++ [.compare,.notify]) last := by
  rw [nested_schedule] at ran
  obtain ⟨before,early,rest⟩ := ran.append
  cases rest with
  | @next _ _ after _ _ report tail =>
    obtain ⟨s,queue,delivered,_⟩ := host_report report
    obtain ⟨_,pending,finish⟩ := tail.append
    obtain ⟨unchecked,unreported,_⟩ := last_jobs finish
    obtain ⟨check,sent⟩ := pending.afterElements
    exact ⟨before,after,s,early,report,queue,delivered,
      check.trans unchecked,sent.trans unreported,tail⟩

end JsProof.Test262.AsyncClassAll
