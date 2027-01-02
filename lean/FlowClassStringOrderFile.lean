import FlowClassStringOrderObserve
import Test262StringSplitOrder

/-! Reuse the original source and the same observed ordering of effects. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplitOrder.OrderFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate)
open PrimitiveHome (key)
open Values (Text Datum)

def program (p : Program) : Code Unit :=
  (invokeSplit p).bind fun pair => inspect pair.2 p.expected

def Complete (p : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) StringSplit.initial)
    (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨t,path⟩
    obtain ⟨⟨log,result⟩,u,called,seen⟩ :=
      Runs.bind_iff.mp (Flow.VM.execution_iff.mp path)
    obtain ⟨ran,rfl⟩ := ran_iff.mp called
    exact ⟨log,result,ran,inspect_iff.mp ⟨t,seen⟩⟩
  rintro ⟨log,result,ran,seen⟩
  obtain ⟨t,checked⟩ := inspect_iff.mpr seen
  exact ⟨t,Flow.VM.execution_iff.mpr (.bind (ran_iff.mpr ⟨ran,rfl⟩) checked)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringSplitOrder.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringSplitOrder.OrderFlow
