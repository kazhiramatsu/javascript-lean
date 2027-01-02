import JModelAsyncWaitClaims

/-!
Remove the signal reaction, settle the derived promise and issue its
one report. The value carried by the job is retained on rejection too.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitReport
open Test262 Test262.AsyncAtomicImmediate
open Values (Datum)
open Flow.Linear (Code machine)
open Objects.Assign (bind_some_iff)
variable {xs : List Datum} {claims : List Assertion} {s : Ledger} {out : ResultLog}

def emit : Code Ledger (List Async.Outcome) :=
  .read fun s => match s.queue with
    | (.signal,r) :: tail =>
      .write (shift s tail) ((SourceQueue.update (fun u => u.settle 2 unitResult)).bind fun _ =>
        .done [r])
    | _ => .blocked "missing signal reaction"

theorem emit_iff : Flow.Runs machine emit s out.reports out.ledger ↔ signal s = some out := by
  rw [emit,Flow.Runs.read_iff,signal]
  cases s.queue with
  | nil => exact ⟨fun h => (by cases h),fun h => nomatch h⟩
  | cons j tail =>
    rcases j with ⟨work,r⟩
    cases work
    case signal =>
      rw [Flow.Runs.write_iff,Flow.Runs.bind_iff]
      cases out with
      | mk ledger reports =>
        constructor
        · rintro ⟨_,v,a,b⟩
          obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp b
          exact bind_some_iff.mpr ⟨v,SourceQueue.update_iff.mp a,rfl⟩
        · intro h
          obtain ⟨_,run,sent⟩ := bind_some_iff.mp h
          cases sent
          exact ⟨(),_,SourceQueue.update_iff.mpr run,.done⟩
    all_goals exact ⟨fun h => (by cases h),fun h => nomatch h⟩

def execute (xs : List Datum) (claims : List Assertion) : Code Ledger (List Async.Outcome) :=
  (AsyncWaitDrain.all xs).bind fun vs =>
    (AsyncWaitClaims.analyze vs claims).bind fun _ => emit

theorem execute_iff :
    Flow.Runs machine (execute xs claims) reserved out.reports out.ledger ↔
    perform xs claims = some out := by
  rw [execute,Flow.Runs.bind_iff,perform]
  constructor
  · rintro ⟨vs,u,start,more⟩
    obtain ⟨_,v,check,done⟩ := Flow.Runs.bind_iff.mp more
    exact bind_some_iff.mpr ⟨(u,vs),AsyncWaitDrain.all_iff.mp start,
      bind_some_iff.mpr ⟨v,AsyncWaitClaims.analyze_iff.mp check,emit_iff.mp done⟩⟩
  · intro h
    obtain ⟨⟨u,vs⟩,start,more⟩ := bind_some_iff.mp h
    obtain ⟨v,check,done⟩ := bind_some_iff.mp more
    exact ⟨vs,u,AsyncWaitDrain.all_iff.mpr start,Flow.Runs.bind_iff.mpr ⟨(),v,
      AsyncWaitClaims.analyze_iff.mpr check,emit_iff.mpr done⟩⟩

theorem finished (ran : Flow.Runs machine (execute xs claims) reserved out.reports out.ledger) :
    Delivered xs claims out := delivered (execute_iff.mp ran)

theorem once_iff (ran : Flow.Runs machine (execute xs claims) reserved out.reports out.ledger) :
    out.reports = [unitResult] ↔ Verified xs claims := (finished ran).once_iff

end JsProof.JSCert.Registered.AsyncWaitReport
