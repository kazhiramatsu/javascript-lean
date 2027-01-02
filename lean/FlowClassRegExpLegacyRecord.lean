import FlowClassRegExpLegacyBind

/-! Even a property write to the same object preserves its
    prototype. This suffices for the later result array inspection. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpLegacyMatch.FrameFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Cell)
open StringScripts (World getter)
open StringScripts.StringFlow (fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpContext (initial invoke Invoked project)
open RegExpContext.ContextFlow (allocate allocate_effect run_effect run_iff projected)
open RegExpLiteral.LiteralFlow (FreshArray observeValue observe_iff observe_effect)
variable {h t : World} {x y z : Frame} {name : Option String} {v old : Objects.Value}

theorem saved :
    Runs machine (save v name) ⟨old,h⟩ () y ↔ Placed old v h name y := by
  refine ⟨fun ok => placed (save_iff.mp ok),?_⟩
  intro ok
  cases ok with
  | direct => exact .done
  | saved assigned =>
    apply save_iff.mpr
    exact Assign.bind_some_iff.mpr ⟨_,(Flow.ScriptCell.reassigned fires).mp
      ((Flow.ScriptCell.assigned fires false).mpr (assigned false)),rfl⟩

theorem array_preserved (fresh : FreshArray h v) (ok : Placed old v h name y) :
    FreshArray y.heap v := by
  cases ok with
  | direct => exact fresh
  | @saved k t assigned =>
    have write := (Flow.ScriptCell.reassigned fires).mp
      ((Flow.ScriptCell.assigned fires false).mpr (assigned false))
    obtain ⟨before,src,guarded⟩ := Assign.bind_some_iff.mp write
    obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp guarded
    cases done
    intro i obj
    obtain ⟨o,node,parent⟩ := fresh i obj
    by_cases eq : i = globalId
    · subst i
      cases Option.some.inj (src.symm.trans node)
      exact ⟨_,Heap.node_setNode src _,parent⟩
    exact ⟨_,(Heap.node_setNode_other _ eq _).trans node,parent⟩

end JsProof.Test262.RegExpLegacyMatch.FrameFlow
