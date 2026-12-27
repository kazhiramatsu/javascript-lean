import Test262AsyncPromiseIterQueue

/-!
A native combinator returns before either handler runs. The rejection
handler observes exactly the same object. Rejection tracking, assertion
failure, duplicate host reports and a pending empty race are distinct.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseIter
open Values

def rejectedState (e : Failure) : Ledger :=
  {reserved.put 0 (.settled (.rejected e.value)) with unhandled := [0]}

theorem reject_returns (op : Op) (e : Failure) (log : Trace) :
    invoke op ⟨.error e,log⟩ = some ⟨rejectedState e,.ok 0⟩ ∧
    (rejectedState e).lookup 0 = some (.settled (.rejected e.value)) ∧
    (rejectedState e).queue = [] ∧ (rejectedState e).unhandled = [0] := by
  cases e <;> exact ⟨rfl,rfl,rfl,rfl⟩

def observed (r : Async.Outcome) : Ledger :=
  (reserved.put 0 (.settled r)).put 1 (.pending [.report])

def queued (r : Async.Outcome) : Batch :=
  {ledger := {observed r with queue := [(.inspect,r)]}}

theorem rejection_handled (e : Failure) :
    listen (rejectedState e) = some (queued (.rejected e.value)).ledger ∧
    (queued (.rejected e.value)).ledger.unhandled = [] ∧
    (queued (.rejected e.value)).inspected = none ∧
    (queued (.rejected e.value)).notices = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem launch_rejected (op : Op) (e : Failure) :
    launch op (.error e) = some (queued (.rejected e.value)) := by
  cases e <;> rfl

def pending : Batch :=
  {ledger := (reserved.put 0 (.pending [.inspect])).put 1 (.pending [.report])}

theorem launch_empty (op : Op) :
    launch op (.ok []) = some (match op with
    | .race => pending
    | .any => queued (.rejected Failure.emptyAggregate.value)
    | .all | .allSettled => queued arrayResult) := by
  cases op <;> rfl

theorem empty_race {f : File} {log : Trace} (op : f.op = .race)
    (empty : prepare f.input = some ⟨.ok [],log⟩) :
    f.run = some pending ∧ pending.ledger.lookup 0 = some (.pending [.inspect]) ∧
    pending.ledger.queue = [] ∧ pending.notices = [] ∧ f.check = false := by
  have ran : f.run = some pending := by
    unfold File.run
    rw [empty]
    change (f.start _ >>= _) = _
    rw [File.start_eq,op]
    rfl
  refine ⟨ran,rfl,rfl,rfl,?_⟩
  unfold File.check
  rw [ran]
  rfl

theorem pending_stuck (f : File) (log : Trace) (phase : Phase) :
    advance f log pending phase = none := rfl

def posted (r : Async.Outcome) (v : Verdict) : Batch :=
  { ledger := {(observed r).put 1 (.settled v.result) with queue := [(.report,v.result)]}
    inspected := some r
    verdict := some v
    notices := v.signals }

def delivered (r : Async.Outcome) (v : Verdict) : Batch :=
  { ledger := ((observed r).put 1 (.settled v.result)).put 2 (.settled undef)
    inspected := some r
    verdict := some v
    notices := v.signals ++ [v.result == undef] }

theorem queued_inspect (f : File) (log : Trace) (r : Async.Outcome) :
    advance f log (queued r) .inspect =
      ((f.callback r).evaluate log [] r).map (posted r) := by
  change ((queued r).shift []).check f log r = _
  unfold Batch.check
  change ((f.callback r).evaluate log [] r >>= _) = _
  cases accepted : (f.callback r).evaluate log [] r with
  | none => rfl
  | some v => cases v <;> rfl

theorem posted_report (f : File) (log : Trace) (r : Async.Outcome) (v : Verdict) :
    advance f log (posted r v) .report = some (delivered r v) := by
  cases v <;> rfl

theorem delivered_complete (r : Async.Outcome) (v : Verdict) :
    (delivered r v).complete = true ↔ v = .verified := by
  cases v with
  | verified => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | complaint | assertion => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩

theorem complaint_twice (r : Async.Outcome) :
    (delivered r .complaint).notices = [false,true] ∧
    (delivered r .complaint).complete = false := ⟨rfl,rfl⟩

theorem failed_assertion (r : Async.Outcome) :
    (delivered r .assertion).notices = [false] ∧
    (delivered r .assertion).ledger.lookup 1 = some (.settled assertionFailure) ∧
    (delivered r .assertion).complete = false := ⟨rfl,rfl,rfl⟩

theorem two_jobs (f : File) (log : Trace) (r : Async.Outcome) :
    drain f log (queued r) [.inspect,.report] =
      ((f.callback r).evaluate log [] r).map (delivered r) := by
  rw [drain,queued_inspect]
  cases (f.callback r).evaluate log [] r with
  | none => rfl
  | some v =>
    change drain f log (posted r v) [.report] = _
    rw [drain,posted_report]
    rfl

theorem immediate_iff {f : File} {a : Attempt} {r : Async.Outcome}
    (prepared : prepare f.input = some a) (early : launch f.op a.result = some (queued r))
    (planned : plan f.op a.result = [.inspect,.report]) :
    f.check = true ↔ (f.callback r).evaluate a.effects [] r = some .verified := by
  have ran : f.run = ((f.callback r).evaluate a.effects [] r).map (delivered r) := by
    unfold File.run
    rw [prepared]
    change (f.start a >>= _) = _
    rw [File.start_eq,early]
    change drain f a.effects (queued r) (plan f.op a.result) = _
    rw [planned,two_jobs]
  unfold File.check
  rw [ran]
  cases (f.callback r).evaluate a.effects [] r with
  | none => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
  | some v =>
    change (delivered r v).complete = true ↔ some v = some .verified
    exact (delivered_complete _ _).trans ⟨congrArg some,Option.some.inj⟩

theorem rejected_iff {f : File} {e : Failure} {log : Trace}
    (prepared : prepare f.input = some ⟨.error e,log⟩) :
    f.check = true ↔ f.rejected.evaluate log [] (.rejected e.value) = some .verified :=
  immediate_iff (r := .rejected e.value) prepared (launch_rejected f.op e) rfl

end JsProof.Test262.AsyncPromiseIter
