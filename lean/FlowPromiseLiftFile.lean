import FlowPromiseLiftAssert
import FlowTraceFile
import Test262PromiseLift

/-! Script correspondence for then, catch, finally and direct getter
calls with or without the constructor helper. The index and completion
of every trial are retained. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseLiftComposition
open PromiseLift
open Objects (ObjectId)
open Flow.Linear (Code effect store machine expansion fetch insist)


def Trace (helper : Bool) (f : File) (os : List End) :=
  f.helper = helper ∧ f.trials.isEmpty = false ∧ Trials f.trials os

theorem trace_iff (helper : Bool) (f : File) (os : List End) :
    Trace helper f os ↔ f.helper = helper ∧ f.Execution os := by
  rw [Trace,trials_iff]
  exact ⟨fun h => ⟨h.1,⟨h.2.1,h.2.2⟩⟩,fun h => ⟨h.1,h.2.present,h.2.steps⟩⟩

theorem Trace.post {helper : Bool} {f : File} {os : List End}
    (h : Trace helper f os) : f.Post os :=
  ((trace_iff ..).mp h).2.post

theorem check_iff (helper : Bool) (f : File) :
    f.check helper = true ↔ ∃ os, Trace helper f os := by
  rw [File.check_iff]
  constructor
  · rintro ⟨used,os,ran⟩; exact ⟨os,(trace_iff ..).mpr ⟨used,ran⟩⟩
  · rintro ⟨os,ok⟩
    obtain ⟨used,ran⟩ := (trace_iff ..).mp ok
    exact ⟨used,os,ran⟩

def Pass (helper : Bool) := TraceFile.Pass lexAll parse (Trace helper)

theorem pass_iff {helper strict : Bool} {effective : String} :
    Pass helper strict effective ↔ PromiseLift.Pass helper strict effective :=
  TraceFile.transport (trace_iff helper)

theorem pass {src header body : String} {ts : Tokens} {f : File} {helper : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check helper = true)
    (strict : Bool) : Pass helper strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (check_iff helper f) ok strict

end JsProof.Test262.PromiseLiftComposition
