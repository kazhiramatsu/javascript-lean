import FlowAsyncElementsInspect

/-! Each job opens its own effects. Forwarding settles two different
    capabilities in order. The report job runs once and only after a
    successful fulfillment of the adopted promise. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open AsyncElements (Job Ledger undef)
variable {m : System} {s : World}

def awaited : Async.Outcome → Code Unit
  | .fulfilled (.scalar x) =>
    record (fun p => p.settle 0 (.fulfilled (.object 0))) <|
      .read fun w => .write {w with heap := w.whenReady, iterator := some x} (.done ())
  | _ => .blocked "invalid generator return"

def thenable : Async.Outcome → Code Unit
  | .fulfilled (.promise ref) => allocate <|
      record (fun p => p.subscribe ref .forward) (.done ())
  | _ => .blocked "missing adoption reference"

def forward (r : Async.Outcome) : Code Unit :=
  .read fun w => record (fun p => p.settle 1 r) <|
    record (fun p => p.settle (w.ledger.fresh - 1) undef) (.done ())

def report : Async.Outcome → Code Unit
  | .fulfilled (.scalar .undef) =>
    .read fun w => if !w.reported then
      record (fun p => p.settle 2 undef) <|
        .read fun t => .write {t with reported := true} (.done ())
    else .blocked "duplicate report"
  | _ => .blocked "invalid report result"

def handler (sig : Signal) : Turn → Code Unit
  | (.awaitReturn,r) => awaited r
  | (.inspect,r) => inspectJob sig r
  | (.thenable,r) => thenable r
  | (.forward,r) => forward r
  | (.report,r) => report r

theorem Completes.done : Completes m (.done ()) s (some s) := by
  intro t
  rw [Runs.done_iff,and_iff_right rfl,Option.some.injEq]

theorem await_exact (sig : Signal) (r : Async.Outcome) :
    Completes m (awaited r) s (AsyncElements.consume sig.act s .awaitReturn r) := by
  cases r with
  | rejected => exact Completes.blocked
  | fulfilled v =>
    cases v <;> try exact Completes.blocked
    rw [AsyncElements.consume,awaited]
    apply Completes.record
    intro p
    exact Completes.read Completes.stop

theorem thenable_exact (sig : Signal) (r : Async.Outcome) :
    Completes m (thenable r) s (AsyncElements.consume sig.act s .thenable r) := by
  cases r with
  | rejected => exact Completes.blocked
  | fulfilled v =>
    cases v <;> try exact Completes.blocked
    rw [AsyncElements.consume,thenable]
    apply Completes.allocate
    apply Completes.record
    exact fun _ => Completes.done

theorem forward_exact (sig : Signal) (r : Async.Outcome) :
    Completes m (forward r) s (AsyncElements.consume sig.act s .forward r) := by
  rw [AsyncElements.consume,forward]
  apply Completes.read
  apply Completes.record
  intro p
  apply Completes.record
  exact fun _ => Completes.done

theorem report_exact (sig : Signal) (r : Async.Outcome) :
    Completes m (report r) s (AsyncElements.consume sig.act s .report r) := by
  cases r with
  | rejected => exact Completes.blocked
  | fulfilled v =>
    cases v <;> try exact Completes.blocked
    rename_i x
    cases x <;> try exact Completes.blocked
    apply Completes.read
    rw [AsyncElements.consume,guard]
    split
    · apply Completes.record
      exact fun _ => Completes.read Completes.stop
    · exact Completes.blocked

theorem handler_exact (fit : classes.Fits machine m) (sig : Signal) (job : Turn) :
    Completes m (handler sig job) s (AsyncElements.consume sig.act s job.1 job.2) := by
  obtain ⟨j,r⟩ := job
  cases j with
  | awaitReturn => exact await_exact sig r
  | inspect => exact inspect_exact fit sig r
  | thenable => exact thenable_exact sig r
  | forward => exact forward_exact sig r
  | report => exact report_exact sig r

end JsProof.Test262.AsyncElementsComposition
