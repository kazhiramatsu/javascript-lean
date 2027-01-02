import FlowClassStringTrimSum

/-! The same bound variable and result heap witness the script and the trim assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrimJoin.SumFlow
open Objects
open Objects.Strings
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms insist insisting)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open StringMethodLoan.LoanFlow (resolve resolve_iff)
open StringPlus.AddFlow (link_iff chainPlan eval_iff)
open StringTrim (initial trim)
open StringTrim.TrimFlow (compare_iff examine_iff)

def Complete (p : Program) := ∃ w, Trace p w

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨w,run⟩
    obtain ⟨s,h,v,t,u,all⟩ := trace_iff.mp run
    exact ⟨s,h,v,t,u,w,all⟩
  rintro ⟨s,h,v,t,u,w,all⟩
  exact ⟨w,trace_iff.mpr ⟨s,h,v,t,u,all⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringTrimJoin.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringTrimJoin.SumFlow
