import FlowClassRegExpClosureTrace
import FlowClassRegExpQuery
import Test262RegExpCustom

/-! Specialize the common closure script to Symbol.search, with user-supplied accessors for the cursor and the result index. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCustom.CustomFlow
open RegExpClosures
open RegExpClosures.ClosureFlow (engine engine_models accessPlan accesses CallsPlan Implements)

def request : CallsPlan := fun x i =>
  Flow.QuerySchedule.invoke (engine x) (accessPlan x) (RegExpClosures.ops x) (.object i)

theorem implemented : Implements request relation := by
  intro x i arg out t
  exact Flow.QuerySchedule.invoked (engine_models x) (accesses x)

def Complete := ClosureFlow.Complete .search request

theorem complete_iff {p} : Complete p ↔ Verified p := ClosureFlow.complete_iff implemented

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpCustom.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpCustom.CustomFlow
