import FlowLinearRecord
import FlowLinearIsolate
import Test262AsyncPromiseInvokeExec

/-!
Look up return, call it if present, and record its counter increment.
Only after those effects does the incoming completion select the result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseInvokeComposition
open AsyncPromiseInvoke
open AsyncPromiseIter (Event Ledger Batch)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)
open Flow.Linear.Record (notes record notes_eq record_eq)

abbrev Log := AsyncPromiseIter.Trace
abbrev Recording := Code Log

def getReturn : Closing → Recording Cleanup
  | .absent => record [.returnGet] .missing
  | .getterThrows => record [.returnGet] (.abrupt .cleanup)
  | .method object => record [.returnGet,.close,.returned] (.result object)
  | .throws => record [.returnGet,.close,.returned] (.abrupt .cleanup)

theorem return_eq (m : Closing) (before : Log) :
    effect (getReturn m) before = some (m.perform.1,before ++ m.perform.2) := by
  cases m <;> rw [getReturn,record_eq] <;> rfl

def finish (m : Closing) (saved : Except Reason Unit) : Recording (Except Reason Unit) :=
  (getReturn m).bind fun t => .done (afterCleanup saved t)

theorem finish_eq (m : Closing) (saved : Except Reason Unit) (before : Log) :
    effect (finish m saved) before = some (close m saved before) := by
  rw [finish,Flow.Linear.sequence,return_eq]
  rfl

theorem preserved (m : Closing) (reason : Reason) (before : Log) :
    Flow.VM.Trace expansion (Flow.VM.start (finish m (.error reason)) before)
      (Flow.VM.start (.done (.error reason)) (before ++ m.perform.2)) := by
  rw [Flow.Linear.trace_iff,finish_eq,prior_throw]

def nextFailure (op : AsyncPromiseIter.Op) (c : Invocation) (fn : Callable) (v : AsyncPromiseInvoke.Value) :
    Recording (Stage × Reason) :=
  match fn with
  | .poison why => record [.resolveCall] (.resolveCall c.constructor.construct.lookupOwner,why)
  | .intrinsic =>
    match c.constructor.construct.lookupOwner,v,c.andThen with
    | .native,.promise status,.getThrows =>
      record [.resolveCall,.thenGet] (.thenGet status,.saved)
    | .native,.promise status,.callThrows =>
      record [.resolveCall,.thenGet,.thenCall] (.thenCall status op,.saved)
    | _,_,_ => .blocked "no failing invocation in this fragment"

def append (before : Log) (failed : Failure) :=
  ((failed.stage,failed.reason),before ++ failed.log)

theorem next_eq (op : AsyncPromiseIter.Op) (c : Invocation) (fn : Callable)
    (v : AsyncPromiseInvoke.Value) (before : Log) :
    effect (nextFailure op c fn v) before = (attempt op c fn v).map (append before) := by
  cases fn with
  | poison => rw [nextFailure,record_eq]; rfl
  | intrinsic =>
    unfold nextFailure attempt
    dsimp only
    cases c.constructor.construct.lookupOwner <;> cases v <;> cases c.andThen <;>
      first | rfl | rw [record_eq]; rfl

end JsProof.Test262.AsyncPromiseInvokeComposition
