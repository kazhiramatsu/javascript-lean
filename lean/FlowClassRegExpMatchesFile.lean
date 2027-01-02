import FlowClassRegExpMatchInvoke
import FlowClassRegExpSharedInvoke

/-! Ordinary RegExp symbol matching with the previously installed registry and matcher slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatches.MatchesFlow
open Flow.Linear (machine)
open StringScripts.StringFlow (fire fires)
open RegExpProtocol.ProtocolFlow (matcher matcher_models CallsPlan Implements File file_iff)

def request : CallsPlan := fun src ms =>
  Flow.MatchSchedule.invoke (matcher src ms) fire (ops src ms)

theorem implemented : Implements request relation := by
  intro src ms h v arg out t
  exact Flow.MatchSchedule.invoked (lib := ops src ms) (matcher_models src ms) fires

def Complete := File .matches request

theorem complete_iff {p} : Complete p ↔ Verified p := file_iff implemented

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpMatches.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpMatches.MatchesFlow
