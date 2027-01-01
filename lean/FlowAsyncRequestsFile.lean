import FlowAsyncRequestsPrefix
import FlowAsyncEdgeFile

/-!
The helper selects the parser for sequential await. All three clients
receive the same VM and FIFO interpretation, including unsuccessful
drained runs with a recorded assertion mismatch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncRequestsComposition
open AsyncGeneratorRequests
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Pass (helper : Bool) := AsyncEdgeComposition.File AsyncGeneratorRequests.lexAll
  (AsyncGeneratorRequests.parse helper) AsyncGeneratorRequests.Program.driver implementation

variable {strict helper : Bool} {effective : String}

theorem pass_iff :
    Pass helper strict effective ↔ AsyncGeneratorRequests.Pass helper strict effective :=
  AsyncEdgeComposition.file_iff

theorem interpreted_iff :
    Pass helper strict effective ↔ AsyncGeneratorRequests.Interpreted helper strict effective :=
  pass_iff.trans AsyncGeneratorRequests.interpreted_iff.symm

theorem pass {header body source : String} {ts : AsyncGeneratorRequests.Tokens} {p : Client}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncGeneratorRequests.lexAll body = .ok ts)
    (read : AsyncGeneratorRequests.parse helper ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass helper strict (script strict source) :=
  pass_iff.mpr (AsyncGeneratorRequests.pass bind comment tokens read ok strict)

theorem mismatch_blocks {p : Client} {s t jobs} (run : (implementation p).Returned s jobs t)
    (wrong : ∃ c ∈ t.data.actor.log.witnesses, c.actual ≠ c.expected) :
    ¬ (implementation p).Passes := by
  have replay := ((implementation p).budget (fuel := jobs.length)).mpr
    ⟨s,jobs,run,Nat.le_refl _⟩
  intro pass
  exact AsyncGeneratorRequests.Program.failed replay wrong ((implementation p).passes_iff.mp pass)

theorem Pass.evidence (h : Pass helper strict effective) :
    ∃ ts p s js t, LexedWith AsyncGeneratorRequests.lexAll strict effective ts ∧
      AsyncGeneratorRequests.parse helper ts = some p ∧ p.helper = helper ∧
      Trace p s js t ∧ Evidence p s js t ∧
      PromiseSpec.Conforms (PromiseSpec.callbacks p.driver) js ∧
      PromiseSpec.Conforms (rules p) js := by
  obtain ⟨ts,p,tokens,read,s,js,t,run⟩ := h
  exact ⟨ts,p,s,js,t,tokens,read,parsed read,run,trace_iff.mp run,
    run.both (AsyncGeneratorRequests.implements p)⟩

end JsProof.Test262.AsyncRequestsComposition
