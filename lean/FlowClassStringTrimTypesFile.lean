import FlowClassStringTrimReport

/-! Both script modes must complete. The arguments receiver can have different descriptors between the two runs, so each mode has its own final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrimTypes.TypesFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence insist insisting expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode allocate fire fires)
open StringTrim.TrimFlow (borrow borrow_iff loan_iff First first_trim dispatch_iff)
open PrimitiveHome (key)

def Complete (p : Program) := ∀ strict, ∃ t, Trace strict p t

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · intro ready strict
    obtain ⟨t,trace⟩ := ready strict
    obtain ⟨i,h,built,seen⟩ := trace_iff.mp trace
    exact ⟨i,h,t,built,seen⟩
  intro verified strict
  obtain ⟨i,h,t,made,seen⟩ := verified strict
  exact ⟨t,trace_iff.mpr ⟨i,h,made,seen⟩⟩

theorem accepted_iff {p} : Complete p ↔ check p = true := by
  refine ⟨?_,fun hit => complete_iff.mpr (verified hit)⟩
  intro ok
  obtain ⟨a,one⟩ := ok false
  obtain ⟨b,two⟩ := ok true
  rw [check,exact_trace.mp one,exact_trace.mp two]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringTrimTypes.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringTrimTypes.TypesFlow
