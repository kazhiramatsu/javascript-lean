import FlowClassSymbolMethodStep

/-! The VM trace preserves the symbolic output and observations for every
    starting pool. Earlier pools additionally realize all recorded identities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.SymbolMethod.MethodFlow
open SymbolPrototype
open SymbolRegistryScript (State V Output Fault)
open SymbolRegistryScript.RegistryFlow (Code expr expr_effect)
open Symbols (Pool Token)
open Flow.Linear (effect sequence fetch insist machine isolate effect_of_implements)
open Flow.Linear.Commands (receipt)

open SymbolRegistryScript.RegistryFlow (Evidence evidence_iff)

def Executed (prior : Pool) (p : Program) (s t : State) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (command prior) p) s)
    (Flow.VM.start (.done ()) t)

theorem executed_iff {prior p s t} : Executed prior p s t ↔ Steps p s t :=
  (Flow.Linear.Commands.series_trace (walk := fun st xs => run xs st)
    (command_effect prior) (fun _ => rfl) (fun _ _ _ => rfl) p).trans run_iff

theorem append {prior xs ys s t} :
    Executed prior (xs ++ ys) s t ↔ ∃ u, Executed prior xs s u ∧ Executed prior ys u t :=
  Flow.Series.trace_append

theorem pool_independent {prior p s t} (ran : Executed prior p s t) (other : Pool) :
    Executed other p s t :=
  executed_iff.mpr (executed_iff.mp ran)

def Success (p : Program) :=
  ∃ t, (∀ prior, Executed prior p {} t) ∧ Evidence t

theorem verified_iff {p} : Success p ↔ Verified p := by
  constructor
  · rintro ⟨t,ran,observed⟩
    exact ⟨symbol_box,lineage,inherited,getter_primitive,getter_wrapper,
      fun pool i hint => (Flow.Coercion.converts (models pool)).mp
        (Flow.Linear.runs_iff.mpr (primitive_effect pool hint i)),
      fun s m x _ => invoke_sound s m x,t,executed_iff.mp (ran []),evidence_iff.mp observed⟩
  · intro proof
    obtain ⟨t,steps,observed⟩ := proof.execution
    exact ⟨t,fun _ => executed_iff.mpr steps,evidence_iff.mpr observed⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Success p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ SymbolMethod.Pass strict effective := by
  constructor
  · rintro ⟨a,b,ts,p,l,r,run⟩
    exact ⟨a,b,ts,p,l,r,verified_iff.mp run⟩
  · rintro ⟨a,b,ts,p,l,r,run⟩
    exact ⟨a,b,ts,p,l,r,verified_iff.mpr run⟩

end JsProof.Test262.SymbolMethod.MethodFlow
