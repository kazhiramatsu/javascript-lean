import FlowClassSymbolRegistryReplay

/-! One execution model for both parsers. The ordinary reader forbids
    references to the second realm. Registry replay is shared by both. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.SymbolRegistryScript.RegistryFlow
open Values (Text)
open Symbols
open BigIntMethod (Origin Visits)
open BoxedMethod.MethodFlow (fire dispatches)
open Flow.Linear (effect sequence fetch insist machine isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

def Executed (p : Program) (s t : State) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile command p) s)
    (Flow.VM.start (.done ()) t)

theorem executed_iff {p s t} : Executed p s t ↔ Run p s t :=
  (Flow.Linear.Commands.series_trace (walk := fun st xs => execute xs st)
    command_effect (fun _ => rfl) (fun _ _ _ => rfl) p).trans execute_iff

theorem append {xs ys s t} :
    Executed (xs ++ ys) s t ↔ ∃ u, Executed xs s u ∧ Executed ys u t :=
  Flow.Series.trace_append

def Success (p : Program) := ∃ t, Executed p {} t ∧ Evidence t

theorem verified_iff {p} : Success p ↔ Verified p := by
  constructor
  · rintro ⟨t,ran,observed⟩
    refine ⟨?_,SymbolRealm.resolved,?_,t,executed_iff.mp ran,evidence_iff.mp observed⟩
    · intro r call
      exact SymbolRealm.RealmFlow.get_iff.mp
        (Flow.Linear.runs_iff.mpr (SymbolRealm.RealmFlow.global_effect r call))
    · intro h
      exact (Flow.Coercion.converts (models h)).mp (Flow.Linear.runs_iff.mpr (convert_effect h))
  · intro proof
    obtain ⟨t,run,observed⟩ := proof.execution
    exact ⟨t,executed_iff.mpr run,evidence_iff.mpr observed⟩

def Pass (foreign strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    Parser.read foreign ts = some p ∧ Success p

theorem pass_iff {strict effective} :
    Pass false strict effective ↔ SymbolRegistry.Pass strict effective := by
  constructor
  · rintro ⟨a,b,ts,p,l,r,run⟩
    exact ⟨a,b,ts,p,l,r,verified_iff.mp run⟩
  · rintro ⟨a,b,ts,p,l,r,run⟩
    exact ⟨a,b,ts,p,l,r,verified_iff.mpr run⟩

theorem realm_pass_iff {strict effective} :
    Pass true strict effective ↔ SymbolRegistryRealm.Pass strict effective := by
  constructor
  · rintro ⟨a,b,ts,p,l,r,run⟩
    exact ⟨a,b,ts,p,l,r,verified_iff.mp run⟩
  · rintro ⟨a,b,ts,p,l,r,run⟩
    exact ⟨a,b,ts,p,l,r,verified_iff.mpr run⟩

end JsProof.Test262.SymbolRegistryScript.RegistryFlow
