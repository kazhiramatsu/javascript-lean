import FlowAsyncPromiseDispatchRun
import FlowTraceFile
import Test262AsyncPromiseDispatch

/-!
The source witness gives a cut after every input reaction and before
the observer. At that boundary the full array of payloads is visible,
but the host is still silent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseDispatchComposition
open AsyncPromiseDispatch
open AsyncPromiseIter (Ledger Work Batch)
open AsyncLedger (Step)
open Async (Outcome)
open Flow.Linear (Code effect store machine expansion fetch insist)

open AsyncPromiseIter (Phase)

theorem Trace.before_observer {f : File} {out : ResultView} (h : Trace f out) :
    ∃ ctx final first mid,
      out.call = ⟨ctx,.ok final⟩ ∧
      Flow.Runs machine (opening f) {} ⟨ctx,.ok final⟩ final.ledger ∧
      final.counts.gets = ctx.selected.descriptor.getter.toNat ∧
      out.call.start f.route = some first ∧
      Flow.VM.Trace expansion (Flow.VM.start
        (queue f final.counts ((List.range final.index).map Phase.item)) first)
        (Flow.VM.start (.done ()) mid) ∧
      mid.batch.notices = [] ∧ mid.batch.inspected = none ∧
      mid.seen = f.setup.outcomes ∧
      Flow.VM.Trace expansion (Flow.VM.start (queue f final.counts f.route.tail) mid)
        (Flow.VM.start (.done ()) out.last) := by
  obtain ⟨ctx,final,call,reg,_,_,_,gets,first,mid,_,_,started,_,_,_,items,
    silent,idle,seen,tail,_⟩ := ((trace_iff ..).mp h).post
  exact ⟨ctx,final,first,mid,call,opening_iff.mpr reg,gets,by rw [call]; exact started,
    queue_iff.mpr items,silent,idle,seen,queue_iff.mpr tail⟩

theorem check_iff (f : File) : f.check = true ↔ ∃ out, Trace f out := by
  rw [File.check_iff]
  exact ⟨fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mpr h⟩,fun ⟨s,h⟩ => ⟨s,(trace_iff ..).mp h⟩⟩

def Pass := TraceFile.Pass lexAll parse Trace

variable {strict : Bool} {effective : String}

theorem pass_iff : Pass strict effective ↔ AsyncPromiseDispatch.Pass strict effective :=
  TraceFile.transport trace_iff

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff f) ok strict

theorem Pass.completed (file : Pass strict effective) :
    ∃ ts f ctx final last, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧
      Trace f ⟨⟨ctx,.ok final⟩,last⟩ ∧ f.Post ctx final last := by
  obtain ⟨ts,f,⟨x,last⟩,lex,read,run⟩ := file
  obtain ⟨ctx,final,eq,post⟩ := ((trace_iff ..).mp run).post
  change x = _ at eq
  subst x
  exact ⟨ts,f,ctx,final,last,lex,read,run,post⟩

end JsProof.Test262.AsyncPromiseDispatchComposition
