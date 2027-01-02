import FlowClassRegExpQuery
import FlowClassRegExpSharedInvoke

/-! Ordinary RegExp search with the previously installed registry and matcher slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpQuery.QueryFlow
open Flow.Linear (machine)
open StringScripts.StringFlow (fire fires)
open RegExpProtocol.ProtocolFlow (engine engine_models CallsPlan Implements File file_iff)

def request : CallsPlan := fun src ms =>
  Flow.QuerySchedule.invoke (engine src ms) fire (ops src ms)

theorem implemented : Implements request relation := by
  intro src ms h v arg out t
  exact Flow.QuerySchedule.invoked (engine_models src ms) fires

def Complete := File .search request

theorem complete_iff {p} : Complete p ↔ Verified p := file_iff implemented

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpQuery.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpQuery.QueryFlow
