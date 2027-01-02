import FlowClassRegExpStatementWeaken

/-! For each accepted ordinary-declaration prefix, the old postcondition
    also holds for a reference one slot past the real literal. No Flow
    run on the same input and heap can produce this reference. -/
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

theorem shifted {h name input i r} (global : h.node globalId = some root) (known : Accessible h)
    (ok : Evaluated h ⟨.functionDecl name,input⟩ i r) (extra : Object) :
    ∃ j u, run (h.allocate extra).2 ⟨.functionDecl name,input⟩ = some (j,u) := by
  obtain ⟨_,_,made,built⟩ := second ok
  obtain ⟨u,decl⟩ := shifted_entry made global extra
  obtain ⟨_,node,slot⟩ := known
  have access : Accessible (h.allocate extra).2 :=
    ⟨_,Heap.allocate_preserves node extra,slot⟩
  obtain ⟨⟨q,j,t⟩,hit⟩ := ready built _ (constructor_read access decl)
  exact ⟨j,t,Assign.bind_some_iff.mpr ⟨u,setup_iff.mp decl,
    Assign.bind_some_iff.mpr ⟨(q,j,t),hit,rfl⟩⟩⟩

theorem heap_gap {name input} (ok : Verified ⟨.functionDecl name,input⟩) :
    ∃ j t, Evaluated initial.heap ⟨.functionDecl name,input⟩ j t ∧
      j = initial.heap.nodes.length + 3 ∧
      ∀ strict u, ¬ Trace strict ⟨.functionDecl name,input⟩ initial.heap (produced j) u := by
  obtain ⟨_,_,ran⟩ := ok
  have root : initial.heap.node globalId = some ((initial.heap.node globalId).getD {}) := rfl
  obtain ⟨j,t,hit⟩ := shifted root entry ran {}
  have count : j = initial.heap.nodes.length + 3 := by
    rw [next_id hit,Heap.allocate,List.length_append,List.length_singleton]
  refine ⟨j,t,weaken (evaluated hit),count,?_⟩
  intro strict u trace
  exact Nat.succ_ne_self _ (count.symm.trans (next_id (exact_iff.mp trace)))

end JsProof.Test262.RegExpStatement.StatementFlow
