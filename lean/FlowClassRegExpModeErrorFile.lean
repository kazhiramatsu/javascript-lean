import FlowClassRegExpCatch
import Test262RegExpModeError

/-! Mode-header failures. The operational judgment in the existing
    proof includes execution of the syntax-error constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpModeError.ModeFlow
open Objects
open StringScripts (World)
open RegExpInvalid (initial raised)
open RegExpInvalid.ErrorFlow (Trace trace_iff)

def Complete (x : Program) :=
  Trace RegExpModeHeader.invalid x .assertThrows raised.2

theorem check_iff {x} : Complete x ↔ check x = true :=
  ⟨fun ran => (trace_iff.mp ran).1,fun hit => trace_iff.mpr ⟨hit,rfl⟩⟩

theorem complete_iff {x} : Complete x ↔ Verified x := by
  refine ⟨fun ran => verified (check_iff.mp ran),?_⟩
  intro ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,result⟩ := ok.thrown
  have step := Flow.Linear.runs_iff.mp
    ((RegExpInvalid.ErrorFlow.call_iff RegExpModeHeader.invalid x).mpr result)
  rw [RegExpInvalid.ErrorFlow.call_effect] at step
  apply trace_iff.mpr
  split at step
  · exact ⟨by assumption,rfl⟩
  · cases step

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ RegExpModeError.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpModeError.ModeFlow
