import FlowAsyncPromiseReactionRun
import FlowTraceFile
import Test262AsyncPromiseReaction

/-!
The source fixes helper availability. Reaction receivers and lexical
mode are carried through the same mode-specific execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseReactionComposition
open AsyncPromiseReaction hiding effect
open Async (Outcome)
open Flow.ShortSeries (compile finish)
open Flow.Linear (Code effect expansion store fetch insist)


variable {helpers strict : Bool} {effective : String}

theorem verify (strict : Bool) (p : Program) : p.verify strict = true ↔ ∃ t, Trace strict p t := by
  rw [verify_iff]
  exact ⟨fun ⟨t,h⟩ => ⟨t,(trace_iff ..).mpr h⟩,fun ⟨t,h⟩ => ⟨t,(trace_iff ..).mp h⟩⟩

theorem required (m : Modes) (p : Program) :
    check m p = true ↔ ∀ b, m.includes b = true → ∃ t, Trace b p t := by
  rw [check_iff]
  exact ⟨fun h b mode => let ⟨t,r⟩ := h b mode; ⟨t,(trace_iff ..).mpr r⟩,
    fun h b mode => let ⟨t,r⟩ := h b mode; ⟨t,(trace_iff ..).mp r⟩⟩

def Pass (helpers strict : Bool) := TraceFile.Pass lexAll (parse helpers) (Trace strict) strict

theorem pass_iff : Pass helpers strict effective ↔ AsyncPromiseReaction.Pass helpers strict effective :=
  TraceFile.transport (trace_iff strict)

theorem pass {src header body : String} {ts : Tokens} {p : Program} {required : Modes}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse helpers ts = some p)
    (ok : check required p = true) (strict : Bool) (mode : required.includes strict = true) :
    Pass helpers strict (script strict src) :=
  TraceFile.from_check bind comment tokens parsed (verify strict p)
    (verify_iff.mpr (check_iff.mp ok strict mode)) strict

theorem Pass.completed (file : Pass helpers strict effective) :
    ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse helpers ts = some p ∧
      p.helper = helpers ∧ Trace strict p t ∧ AsyncPromiseReaction.Post strict p t := by
  obtain ⟨ts,p,t,lex,read,run⟩ := file
  exact ⟨ts,p,t,lex,read,(parse_iff.mp read).2,run,((trace_iff ..).mp run).post⟩

end JsProof.Test262.AsyncPromiseReactionComposition
