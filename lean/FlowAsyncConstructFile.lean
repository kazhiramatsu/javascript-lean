import FlowAsyncConstructDriver
import FlowAsyncEdgeFile

/-!
The dynamic construction fragment assumes that the host permits
compilation from strings. Each source is bound to both parse goals,
the original caller and the same drained reaction history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncConstructComposition
open AsyncConstruct
open Values (Text Datum)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Pass := AsyncEdgeComposition.File AsyncConstruct.lexAll AsyncConstruct.parse
  driver implementation

variable {strict : Bool} {effective : String}

theorem pass_iff : Pass strict effective ↔ AsyncConstruct.Pass strict effective :=
  AsyncEdgeComposition.file_iff

theorem interpreted_iff :
    Pass strict effective ↔ AsyncConstruct.Interpreted strict effective :=
  pass_iff.trans AsyncConstruct.interpreted_iff.symm

theorem pass {header body source : String} {ts : AsyncConstruct.Tokens} {p : Client}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncConstruct.lexAll body = .ok ts)
    (read : AsyncConstruct.parse ts = some p) (ok : checked p = true) (strict : Bool) :
    Pass strict (script strict source) :=
  pass_iff.mpr (AsyncConstruct.pass bind comment tokens read ok strict)

theorem Pass.evidence (h : Pass strict effective) :
    ∃ ts p s js t, LexedWith AsyncConstruct.lexAll strict effective ts ∧
      AsyncConstruct.parse ts = some p ∧ Trace p s js t ∧ Origin p ∧
      view t.data = expected p ∧ js.map Prod.fst = (expected p).history ∧
      PromiseSpec.Conforms (PromiseSpec.callbacks (driver p)) js ∧
      PromiseSpec.Conforms (rules p) js := by
  obtain ⟨ts,p,tokens,read,s,js,t,run⟩ := h
  obtain ⟨made,out,events,_⟩ := origin run
  exact ⟨ts,p,s,js,t,tokens,read,run,made,out,events,run.both (AsyncConstruct.implements p)⟩

end JsProof.Test262.AsyncConstructComposition
