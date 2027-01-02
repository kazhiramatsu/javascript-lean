import FlowClassRegExpSiteRaise
import FlowClassRegExpResultSetup
import FlowClassRegExpPartsMethods
import Test262RegExpSplitSpecies

/-! RHS evaluation preserves the distinction between a replacement
    function carrying a throwing constructor and Date.now. Only the method
    is read. No clock access or timing assumption enters this proof. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitSpecies.SiteFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open RegExpMatch.AccessFlow (path path_effect resolves assign)
open RegExpMatch.SpeciesFlow (constructorFunction closure_effect)
open RegExpResult.ResultFlow (assign_iff create_iff)
open RegExpArray.ArrayFlow (create)
open RegExpSplitSite (onHolder onReceiver)
open RegExpIterator (functionPrototype)
open SpeciesConstructor (ctorKey)
open Values (Text)

def evaluate : Input → Code (V × Mark)
  | .operand x => (RegExpProtocol.ProtocolFlow.operand none x).bind fun v => .done (v,none)
  | .object => (allocate (proto 0)).bind fun i => .done (.object i,none)
  | .clock => (path nowPath).bind fun _ => .done (.object now,none)
  | .poison => constructorFunction.bind fun fn => .done (.object fn,some fn)

theorem evaluate_iff {h x v n t} :
    Runs machine (evaluate x) h (v,n) t ↔ InputRead h x v n t := by
  constructor
  · intro ran
    cases x with
    | operand =>
      obtain ⟨_,_,loaded,done⟩ := Runs.bind_iff.mp ran
      cases done
      obtain ⟨ok,rfl⟩ := RegExpProtocol.ProtocolFlow.operand_iff.mp loaded
      exact .operand ok
    | object =>
      obtain ⟨i,u,allocated,done⟩ := Runs.bind_iff.mp ran
      cases done
      have fresh : h.allocate (proto 0) = (i,t) := Option.some.inj (Flow.Linear.runs_iff.mp allocated)
      have missing := h.allocate_fresh (proto 0)
      rw [fresh] at missing
      exact .object fresh missing
    | clock =>
      obtain ⟨_,_,read,done⟩ := Runs.bind_iff.mp ran
      cases done
      obtain ⟨ok,rfl⟩ := (path_effect ..).run.mp read
      exact .clock (resolves.mp ok) (Constructors.method_not_constructor _)
    | poison =>
      obtain ⟨_,_,allocated,done⟩ := Runs.bind_iff.mp ran
      cases done
      exact .poison (Option.some.inj (Flow.Linear.runs_iff.mp allocated))
  intro ready
  cases ready with
  | operand ok => exact .bind (RegExpProtocol.ProtocolFlow.operand_iff.mpr ⟨ok,rfl⟩) .done
  | object fresh | poison fresh => exact .bind (Flow.Linear.runs_iff.mpr (congrArg some fresh)) .done
  | clock read => exact .bind ((path_effect ..).run.mpr ⟨resolves.mpr read,rfl⟩) .done

end JsProof.Test262.RegExpSplitSpecies.SiteFlow
