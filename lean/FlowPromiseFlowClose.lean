import FlowAsyncPromiseDispatchQueue
import FlowLinearRecord
import Test262PromiseFlowClose

/-!
IteratorClose runs its property access and any method call before
selecting the completion. A cleanup that throws can write a counter
even when an incoming throw determines the result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseFlowComposition
open PromiseFlow
open AsyncPromiseIter (Ledger)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)

abbrev Log := PromiseFlow.Trace
abbrev Recording := Code Log
abbrev TrialCode := Code Unit

abbrev emit := @Flow.Linear.Record.emit Event
abbrev notes := @Flow.Linear.Record.notes Event
abbrev record {A : Type} := @Flow.Linear.Record.record Event A

theorem notes_eq (xs log : Log) :
    store (notes xs) log = some (log ++ xs) := Flow.Linear.Record.notes_eq xs log

theorem record_eq {A : Type} (xs log : Log) (a : A) :
    effect (record xs a) log = some (a,log ++ xs) := Flow.Linear.Record.record_eq xs log a

def invokeReturn : Cleanup → Recording Inner
  | .missing | .undef | .null => .done .absent
  | .invalid _ => record [.cleanupFailed .typeError] (.thrown .typeError)
  | .getterThrows e => record [.cleanupFailed e] (.thrown e)
  | .log k object => record [.callReturn,.write k] (if object then .object else .primitive)
  | .throws k e => record [.callReturn,.write k,.cleanupFailed e] (.thrown e)

def getReturn (method : Cleanup) : Recording Inner :=
  (emit .getReturn).bind fun _ => invokeReturn method

theorem return_eq (method : Cleanup) (log : Log) :
    effect (getReturn method) log = some (method.inner.1,log ++ method.inner.2) := by
  rw [getReturn,Flow.Linear.resume]
  change effect (invokeReturn method) (log ++ [.getReturn]) = _
  cases method <;> first
    | rfl
    | rw [invokeReturn,record_eq,List.append_assoc]; rfl

def finish (done : Bool) (method : Cleanup) (input : PromiseFlow.Completion) : Recording PromiseFlow.Completion :=
  if done then .done input else
    (getReturn method).bind fun result => .done (result.finish input)

theorem finish_eq (done : Bool) (method : Cleanup) (input : PromiseFlow.Completion) (log : Log) :
    effect (finish done method input) log =
      some ((close done method input).1,log ++ (close done method input).2) := by
  cases done with
  | true => rw [no_close,List.append_nil]; rfl
  | false =>
    rw [finish,ite_eq_right (by decide),Flow.Linear.sequence,return_eq]; rfl

theorem precedence (k : Counter) (original later : Cause) (log : Log) :
    Flow.VM.Trace expansion (Flow.VM.start
      (finish false (.throws k later) (.thrown original)) log)
      (Flow.VM.start (.done (.thrown original))
        (log ++ [.getReturn,.callReturn,.write k,.cleanupFailed later])) := by
  rw [Flow.Linear.trace_iff,finish_eq,cleanup_effect]

end JsProof.Test262.PromiseFlowComposition
