import FlowClassExecFailureTrace

/-! Source-level compositional equivalence for abrupt RegExpExec. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpExecError.ErrorFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence effect_of_implements)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpActions (Input Created Handler Installed Resumed operations)
open RegExpActions.ActionFlow (Port Implements Active begin begin_iff enter enter_iff table models)
open RegExpIterator (initial)
open RegExpWord (generatorId)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate operand operand_effect fire fires)
open StringIterationError (Observed)
open RegExpMatchError.ErrorFlow (expect expect_iff)
variable {p : Program} {h t u : World} {x : Input} {y : Handler Body}

def Complete (p : Program) : Prop := ∃ u, Trace p u

theorem complete_iff : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨u,run⟩
    obtain ⟨created,y,answer,t,installed,called,seen⟩ := trace_iff.mp run
    exact ⟨created,y,answer,t,u,installed,called,seen⟩
  rintro ⟨created,y,answer,t,u,installed,called,seen⟩
  exact ⟨u,trace_iff.mpr ⟨created,y,answer,t,installed,called,seen⟩⟩

theorem checked_iff : Complete p ↔ check p = true := by
  refine ⟨?_,fun yes => complete_iff.mpr (verified yes)⟩
  rintro ⟨u,run⟩
  obtain ⟨valid,yes⟩ := exact_trace.mp run
  rw [check,valid,yes]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpWordScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpExecError.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpExecError.ErrorFlow
