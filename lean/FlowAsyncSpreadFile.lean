import Test262PromiseSpecSource
import FlowAsyncSpreadBoundary

/-!
The two spread profiles use the same program. They retain the helper
flag and the mode-specific lexical certificate. The VM, promise rules
and queue assertions share a single first state, history and last state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncSpreadComposition
open AsyncSpread
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith AsyncSpread.lexAll strict effective ts ∧
    AsyncSpread.parse ts = some p ∧ Passes p helper

variable {helper strict : Bool} {effective : String}

theorem pass_iff : Pass helper strict effective ↔ AsyncSpread.Pass helper strict effective := by
  constructor
  · rintro ⟨_,_,lexed,parsed,h⟩
    exact ⟨_,_,lexed,parsed,passes_iff.mp h⟩
  · rintro ⟨_,_,lexed,parsed,h⟩
    exact ⟨_,_,lexed,parsed,passes_iff.mpr h⟩

theorem interpreted_iff :
    Pass helper strict effective ↔ AsyncSpread.Interpreted helper strict effective :=
  pass_iff.trans AsyncSpread.interpreted_iff.symm

theorem pass {header body source : String} {ts : AsyncSpread.Tokens} {p : Client}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (tokens : AsyncSpread.lexAll body = .ok ts) (parsed : AsyncSpread.parse ts = some p)
    (ok : p.check helper = true) (strict : Bool) : Pass helper strict (script strict source) :=
  ⟨ts,p,lexedWith AsyncSpread.lexAll bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem Pass.queue (h : Pass helper strict effective) :
    PromiseSpec.Source AsyncSpread.lexAll AsyncSpread.parse
      AsyncSpread.Program.driver strict effective := by
  obtain ⟨ts,p,tokens,read,_,result⟩ := pass_iff.mp h
  exact PromiseSpec.source_iff.mpr ⟨ts,p,tokens,read,result⟩

theorem Pass.evidence (h : Pass helper strict effective) :
    ∃ ts p first last jobs, LexedWith AsyncSpread.lexAll strict effective ts ∧
      AsyncSpread.parse ts = some p ∧ p.compareHelper = helper ∧
      AsyncDelegate.select p.form = some p.form.selection ∧ Trace p first jobs last ∧
      PromiseSpec.Conforms (rules p) jobs ∧ AsyncSpread.Post p first last jobs ∧
      ∀ fuel, p.driver.run fuel = some last ↔ p.scene.order.length ≤ fuel := by
  obtain ⟨ts,p,lexed,parsed,mode,s,jobs,t,run⟩ := h
  exact ⟨ts,p,s,t,jobs,lexed,parsed,mode,AsyncDelegate.selected p.form,run,
    conforms_iff.mp ⟨s,t,run⟩,post run,budget run⟩

end JsProof.Test262.AsyncSpreadComposition
