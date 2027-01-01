import FlowAsyncPromiseInvokeInspect
import FlowLinearObserve
import Test262AsyncPromiseInvoke

/-!
A chained report consumes one more scheduled job and settles its final
derived promise. The complete batch, including all pending rejection
information, is kept until the terminal checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseInvokeComposition
open AsyncPromiseInvoke
open AsyncPromiseIter (Event Ledger Batch)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)
open Flow.Linear.Record (notes record notes_eq record_eq)

open AsyncPromiseIter (undef assertionFailure)
open AsyncLedger (settleAt batch)

def takeNotice : Async.Job AsyncPromiseIter.Work → Option Async.Outcome
  | (.report,r) => some r
  | _ => none

def announce (r : Async.Outcome) : Code Batch Unit :=
  insist (r == undef || r == assertionFailure) <|
    (settleAt batch 2 undef).bind fun _ => .read fun b =>
      .write {b with notices := b.notices ++ [r == undef]} (.done ())

theorem announce_eq (r : Async.Outcome) (b : Batch) :
    store (announce r) b = b.finish r := by
  rw [announce,Batch.finish]
  cases r == undef || r == assertionFailure with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,Flow.Linear.store_then,AsyncLedger.settleAt_eq]
    change ((b.ledger.settle 2 undef).map _ >>= _) = (b.ledger.settle 2 undef >>= _)
    cases b.ledger.settle 2 undef <;> rfl

def host : Route → Code Batch Unit
  | .inlineReport => .done ()
  | .chain => (receive takeNotice).bind announce

theorem host_eq (route : Route) (b : Batch) :
    store (host route) b = route.finish b := by
  cases route with
  | inlineReport => rfl
  | chain =>
    rw [host,Flow.Linear.store_bind,receive_eq,Route.finish]
    cases b.ledger.queue with
    | nil => rfl
    | cons j tail =>
      obtain ⟨task,r⟩ := j
      cases task with
      | report => exact announce_eq r (b.shift tail)
      | _ => rfl

def execute (f : File) : Code Batch Unit :=
  (prepare f).bind fun failed => (react f failed.log).bind fun _ => host f.route

theorem execute_eq (f : File) :
    store (execute f) initial = f.run := by
  rw [execute,Flow.Linear.store_bind,prepare_eq,File.run]
  cases firstFailure f.operation f.invocation f.input with
  | none => rfl
  | some bad =>
    dsimp only [Option.bind_eq_bind,Option.bind,File.runRejection]
    cases f.route.start bad.reason.value with
    | none => rfl
    | some b =>
      dsimp only [Option.bind_eq_bind,Option.map,Option.bind]
      rw [Flow.Linear.store_then,react_eq]
      cases inspect f bad.log b with
      | none => rfl
      | some t => exact host_eq f.route t

def program (f : File) : Code Batch Unit :=
  (execute f).bind fun _ => Flow.Linear.observe (AsyncLedger.checks id) (.done ())

def Trace (f : File) (last : Batch) :=
  Flow.VM.Trace expansion (Flow.VM.start (program f) initial)
    (Flow.VM.start (.done ()) last)

theorem trace_iff (f : File) (last : Batch) : Trace f last ↔ f.Success last := by
  rw [Trace,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,b,run,obs⟩
    rw [Flow.Linear.observe_iff,AsyncLedger.checks_eq,Flow.Runs.done_iff] at obs
    obtain ⟨ok,_,eq⟩ := obs
    subst b
    rw [Flow.Linear.store_iff,execute_eq,File.run_iff] at run
    exact ⟨run,ok⟩
  · rintro ⟨go,ok⟩
    refine ⟨(),last,Flow.Linear.store_iff.mpr ?_,Flow.Linear.observe_iff.mpr ⟨?_,.done⟩⟩
    · rwa [execute_eq,File.run_iff]
    · rw [AsyncLedger.checks_eq]; exact ok

end JsProof.Test262.AsyncPromiseInvokeComposition
