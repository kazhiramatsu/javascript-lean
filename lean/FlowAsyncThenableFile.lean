import FlowAsyncThenableRun
import FlowTraceFile
import Test262AsyncThenable

/-! Both helper settings share the same body evaluator, FIFO scheduler
and observer. Only the source parser receives the helper capability. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncThenableComposition
open PromiseMethod (Pair World Job)
open Async (Outcome)
open Flow.Linear (Code effect store store_then store_bind store_read store_write store_fetch
  store_prefix store_continue store_test fetch insist modify_eq update_eq)

def Pass (helpers : Bool) := TraceFile.Pass AsyncThenable.lexAll (AsyncThenable.parse helpers) Trace

theorem check_iff (f : File) : f.check = true ↔ ∃ t, Trace f t := by
  rw [f.check_iff]
  exact exists_congr fun t => (trace_iff f t).symm

theorem pass_iff {helpers strict : Bool} {effective : String} :
    Pass helpers strict effective ↔ AsyncThenable.Pass helpers strict effective :=
  TraceFile.transport trace_iff

theorem pass {src header body : String} {helpers : Bool} {ts : AsyncThenable.Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncThenable.lexAll body = .ok ts) (parsed : AsyncThenable.parse helpers ts = some f)
    (ok : f.check = true) (strict : Bool) : Pass helpers strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff f) ok strict

theorem Pass.completed {helpers strict : Bool} {effective : String}
    (h : Pass helpers strict effective) :
    ∃ ts f first jobs last, LexedWith AsyncThenable.lexAll strict effective ts ∧
      AsyncThenable.parse helpers ts = some f ∧ f.helper = helpers ∧
      Run f first jobs last ∧ f.Post last := by
  obtain ⟨ts,f,last,lexed,read,first,jobs,run⟩ := h
  obtain ⟨_,_,_,_,_,_,mode⟩ := AsyncThenable.parsed read
  exact ⟨ts,f,first,jobs,last,lexed,read,mode,run,Trace.post ⟨first,jobs,run⟩⟩

end JsProof.Test262.AsyncThenableComposition
