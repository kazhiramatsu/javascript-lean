import FlowClassStringCaseRows

/-! Whole scripts using locale-independent methods. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCaseLegacy.CaseFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (input input_effect methods models)
open StringMethodLoan (Resolved)
open StringMethodLoan.LoanFlow (resolve resolve_iff borrow borrow_iff register register_iff)
open Strings.Casing (Direction)
open Strings.LocaleCase (admitted)
open Flow.UnicodeSchedule (applyCase allPoints)
open Values (Text)

def Complete (p : Program) := observes p = true ∧ ∃ t, Trace false initial p t

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨obs,t,seen⟩ => ⟨installed,obs,t,trace_iff.mp seen⟩,
   fun ⟨_,obs,t,seen⟩ => ⟨obs,t,trace_iff.mpr seen⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCaseLegacy.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringCaseLegacy.CaseFlow
