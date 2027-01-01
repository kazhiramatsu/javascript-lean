import FlowClassStringSplitRun

/-! Two-way correspondence for the whole script, including the exact
    final array and the evidence for a dense property at every index. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplit.SplitFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode get get_effect fire fires allocate)
open Flow.Linear (effect_of_implements)
open StringCalls.ArgumentFlow (input input_effect asText asText_effect)
open Flow.StringProtocol (getV_iff)

def Complete (p : Program) := ∃ u, Trace p u

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨u,run⟩
    obtain ⟨r,h,t,xs,w,i,first,next,call,made,seen⟩ := trace_iff.mp run
    exact ⟨r,h,t,xs,w,i,u,first,next,call,made,unchanged made,seen⟩
  · rintro ⟨r,h,t,xs,w,i,u,first,next,call,made,_,seen⟩
    exact ⟨u,trace_iff.mpr ⟨r,h,t,xs,w,i,first,next,call,made,seen⟩⟩

theorem check_iff {p} : Complete p ↔ check p = true := by
  refine ⟨?_,fun ok => complete_iff.mpr (verified ok)⟩
  rintro ⟨u,ran⟩
  obtain ⟨r,h,t,xs,w,i,first,next,call,made,seen⟩ := trace_iff.mp ran
  rw [check,run,first]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [borrow_iff.mpr next,Option.bind_some,applied_iff.mpr call,Option.bind_some]
  dsimp only [Option.bind_eq_bind]
  rw [create_iff.mpr made]
  exact compared_iff.mpr seen

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringSplitScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} :
    Pass strict effective ↔ StringSplit.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringSplit.SplitFlow
