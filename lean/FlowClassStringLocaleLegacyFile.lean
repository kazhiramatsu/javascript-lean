import FlowClassStringCaseRows

/-! Whole scripts under the shared locale admission contract. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringLocaleLegacy.CaseFlow
open StringCaseLegacy.CaseFlow (Trace locale_trace_iff)
open StringLocale (initial installed)

def Complete (p : Program) := observes p = true ∧ ∃ t, Trace true initial p t

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨obs,t,seen⟩ => ⟨installed,obs,t,locale_trace_iff.mp seen⟩,
   fun ⟨_,obs,t,seen⟩ => ⟨obs,t,locale_trace_iff.mpr seen⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringLocaleLegacy.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringLocaleLegacy.CaseFlow
