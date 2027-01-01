import FlowAsyncPromiseInvokeRun
import FlowTraceFile

/-!
Replay the exact failure stage and recorded getter and call effects,
then the reaction and host job. A rejection delivered to the selected
observer does not cause a thrown Script completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseInvokeComposition
open AsyncPromiseInvoke
open AsyncPromiseIter (Event Ledger Batch)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)
open Flow.Linear.Record (notes record notes_eq record_eq)

open AsyncPromiseIter (countEvent)

theorem Trace.sequence {f : File} {last : Batch} (h : Trace f last) :
    ∃ bad b t, Flow.VM.Trace expansion
      (Flow.VM.start (first f.operation f.invocation f.input) [])
      (Flow.VM.start (.done (bad.stage,bad.reason)) bad.log) ∧
      Flow.Runs machine (prepare f) initial bad b ∧
      Flow.Runs machine (react f bad.log) b () t ∧
      Flow.Runs machine (host f.route) t () last := by
  obtain ⟨bad,b,t,failed,start,read,report⟩ := ((trace_iff ..).mp h).1
  refine ⟨bad,b,t,first_iff.mpr failed,Flow.Linear.runs_iff.mpr ?_,
    Flow.Linear.store_iff.mpr ?_,Flow.Linear.store_iff.mpr ?_⟩
  · rw [prepare_eq,(firstFailure_iff ..).mpr failed]
    change Option.map (Prod.mk bad) _ = _
    rw [start]; rfl
  · rwa [react_eq]
  · rwa [host_eq]

theorem Trace.after_step {f : File} {last : Batch} {fn it err}
    (done : Trace f last) (res : getResolve f.invocation.resolve = .ok fn)
    (iter : getIterator f.input = .ok it)
    (threw : attempt f.operation f.invocation fn it.value = some err) :
    ∃ failed, f.Post failed last ∧ failed.reason = err.reason ∧ failed.stage = err.stage ∧
      countEvent .resolveCall failed.log = 1 ∧ countEvent .returnGet failed.log = 1 ∧
      countEvent .returned failed.log = it.ret.called ∧
      countEvent .increment failed.log = it.countNext.toNat :=
  ((trace_iff ..).mp done).after_step res iter threw

theorem check_iff (f : File) : f.check = true ↔ ∃ out, Trace f out := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass := TraceFile.Pass lexAll parse Trace

variable {strict : Bool} {effective : String}

theorem pass_iff : Pass strict effective ↔ AsyncPromiseInvoke.Pass strict effective :=
  TraceFile.transport trace_iff

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff f) ok strict

theorem Pass.completed (file : Pass strict effective) :
    ∃ ts f last failed, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      Trace f last ∧ Failed f.operation f.invocation f.input failed ∧ f.Post failed last := by
  obtain ⟨ts,f,last,lex,read,run⟩ := file
  obtain ⟨failed,bad,post⟩ := ((trace_iff ..).mp run).post
  exact ⟨ts,f,last,failed,lex,read,run,bad,post⟩

end JsProof.Test262.AsyncPromiseInvokeComposition
