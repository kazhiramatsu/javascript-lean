import FlowAsyncReentryCut
import FlowAsyncEdgeFile

/-!
Both script modes retain the original parse judgment. The synchronous
profile checks the native promise and drains pending jobs. The async
profile additionally observes the completion callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReentryComposition
open AsyncReentry
open AsyncGeneratorQueue (Step Continuation Response beginRequest)
open Values (Datum Text)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def Pass (asyncFlag strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith AsyncReentry.lexAll strict effective ts ∧
    AsyncReentry.parse ts = some p ∧ p.asyncFlag = asyncFlag ∧ (implementation p).Passes

variable {flag strict : Bool} {effective : String}

theorem pass_iff : Pass flag strict effective ↔ AsyncReentry.Pass flag strict effective := by
  constructor
  · rintro ⟨ts,p,lex,read,mode,ok⟩
    exact ⟨ts,p,lex,read,mode,(implementation p).passes_iff.mp ok⟩
  · rintro ⟨ts,p,lex,read,mode,ok⟩
    exact ⟨ts,p,lex,read,mode,(implementation p).passes_iff.mpr ok⟩

theorem interpreted_iff : Pass flag strict effective ↔ AsyncReentry.Interpreted flag strict effective :=
  pass_iff.trans AsyncReentry.interpreted_iff.symm

theorem pass {header body source : String} {ts : AsyncReentry.Tokens} {p : Client}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncReentry.lexAll body = .ok ts) (read : AsyncReentry.parse ts = some p)
    (ok : checkFor flag p = true) (strict : Bool) : Pass flag strict (script strict source) :=
  pass_iff.mpr (AsyncReentry.pass bind comment tokens read ok strict)

theorem Pass.evidence (h : Pass flag strict effective) :
    ∃ ts p s js t, LexedWith AsyncReentry.lexAll strict effective ts ∧
      AsyncReentry.parse ts = some p ∧ p.asyncFlag = flag ∧ Trace p s js t ∧
      t.data.reports = (if flag then [Async.undef] else []) ∧
      PromiseSpec.Conforms (PromiseSpec.callbacks (driver p)) js ∧
      PromiseSpec.Conforms (rules p) js ∧ Evidence p js := by
  obtain ⟨ts,p,tokens,read,rfl,s,js,t,run⟩ := h
  have both := run.both (AsyncReentry.implements p)
  exact ⟨ts,p,s,js,t,tokens,read,rfl,run,(done_once (trace_iff.mp run)).1,
    both.1,both.2,AsyncReentry.evidence both.2⟩

end JsProof.Test262.AsyncReentryComposition
