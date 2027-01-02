import FlowClassRegExpStatementScopeGap

/-! Function instantiation allocates exactly two objects. The subsequent
    literal is identified by the next array index, independently of flags. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpStatement.StatementFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch isolate)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V allocate fire fires)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringFlags (Realm)
open RegExpModifier (initial createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff)
open RegExpContext.ContextFlow (heapCell Plan)
open Flow.Linear (Cell)
open ReturnFlowComposition (follow follow_eq)

theorem bound_count {h : World} (ok : GlobalVar.bindFunction i h k fn = some t) :
    t.nodes.length = h.nodes.length := by
  obtain ⟨o,_,read,slot,ext,_⟩ := GlobalVar.functionBound getter ok
  cases Option.some.inj ((Flow.ScriptCell.fresh (fn := fn) read slot ext).symm.trans ok)
  simp only [Flow.ScriptCell.afterSet,Flow.ScriptCell.afterDefine,Heap.setNode,List.length_set]

theorem function_count (ok : prepare h (.functionDecl name) = some t) :
    t.nodes.length = h.nodes.length + 2 := by
  obtain ⟨⟨f,p⟩,u,make,install⟩ := Runs.bind_iff.mp (setup_iff.mpr ok)
  exact (bound_count ((Flow.ScriptCell.function_iff fires).mp install)).trans (allocations make)

theorem literal_id {a : Realm} {p q i r}
    (ok : createRx a p = some (q,i,r)) : i = a.heap.nodes.length := by
  rw [createRx] at ok
  split at ok
  next =>
    obtain ⟨_,_,made⟩ := Assign.bind_some_iff.mp ok
    cases made
    rfl
  next => cases ok

theorem next_id {h name input i r} (ok : run h ⟨.functionDecl name,input⟩ = some (i,r)) :
    i = h.nodes.length + 2 := by
  obtain ⟨_,prepared,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨q,j,t⟩,made,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact (literal_id made).trans (function_count prepared)

end JsProof.Test262.RegExpStatement.StatementFlow
