import FlowAsyncPromiseMethodMachine
import Test262PromiseMethod

/-! Effective Script correspondence. The checker's fuel bound occurs
    only in the bounded corollary. Pass quantifies over every finite
    execution accepted by the original profile. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseMethodComposition
open Async (Outcome)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)


def Success (p : PromiseMethod.Program) (helpers : Bool) : Prop :=
  ∃ first history last, Trace p helpers first history last

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith PromiseMethod.lexAll strict effective ts ∧
    PromiseMethod.parse ts = some p ∧ Success p helpers

variable {p : PromiseMethod.Program} {helpers strict : Bool} {effective : String}

theorem success_iff : Success p helpers ↔ p.Passes helpers := by
  constructor
  · rintro ⟨s,js,t,h⟩; exact ⟨s,js,t,execution_iff.mp h⟩
  · rintro ⟨s,js,t,h⟩; exact ⟨s,js,t,execution_iff.mpr h⟩

theorem check_iff : p.check helpers = true ↔
    ∃ s js t, Trace p helpers s js t ∧ js.length ≤ 64 := by
  constructor
  · intro checked
    obtain ⟨s,js,t,ev⟩ := PromiseMethod.Program.checked checked
    refine ⟨s,js,t,execution_iff.mpr ev,?_⟩
    unfold PromiseMethod.Program.check at checked
    cases run : p.run helpers 64 with
    | none => rw [run] at checked; cases checked
    | some u =>
      obtain ⟨w,x,start,steps,n⟩ := PromiseMethod.Program.sound run
      cases Option.some.inj (start.symm.trans ev.start)
      rw [(ev.steps.deterministic steps).1]
      exact n
  · rintro ⟨s,js,t,proof,le⟩
    unfold PromiseMethod.Program.check
    rw [(proof.replay 64).mpr le,Option.any_some]
    exact decide_eq_true (t.verdict_iff.mpr (execution_iff.mp proof).accepted)

theorem pass_iff : Pass helpers strict effective ↔ PromiseMethod.Pass helpers strict effective := by
  constructor
  · rintro ⟨ts,p,tok,parse,h⟩; exact ⟨ts,p,tok,parse,success_iff.mp h⟩
  · rintro ⟨ts,p,tok,parse,h⟩; exact ⟨ts,p,tok,parse,success_iff.mpr h⟩

theorem pass {src header body : String} {ts : PromiseMethod.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : PromiseMethod.lexAll body = .ok ts) (parsed : PromiseMethod.parse ts = some p)
    (checked : p.check helpers = true) (mode : Bool) :
    Pass helpers mode (script mode src) :=
  pass_iff.mpr (PromiseMethod.pass bind comment tokenized parsed checked mode)

theorem Pass.effects (h : Pass helpers strict effective) :
    ∃ ts p s js t, LexedWith PromiseMethod.lexAll strict effective ts ∧
      PromiseMethod.parse ts = some p ∧ Trace p helpers s js t ∧
      PromiseMethod.Post p helpers s js t := by
  obtain ⟨ts,p,lex,parse,s,js,t,trace⟩ := h
  exact ⟨ts,p,s,js,t,lex,parse,trace,trace.effects⟩

end JsProof.Test262.PromiseMethodComposition
