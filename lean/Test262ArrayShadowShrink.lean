import Test262ArrayShadowStore

/-! A failed length change after compatible validation can leave a
proper subset of the old elements. The first non-configurable index
sets the final length. Its prototype is independently preserved. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ArrayShadow
open Objects Objects.Arrays
open DescriptorScripts (Store State)

theorem numeric {h : Store} {d : Objects.Properties.Fields} {i o old n x}
    (node : h.node i = some o) (length : lengthOf o = some (old,true))
    (value : d.value = some (.primitive (.number x))) (size : asLength x = some n) :
    DescriptorScripts.defineArray h i Assign.lengthKey d =
      some (DescriptorScripts.changed h i (changeSize o old true d n)) := by
  rw [DescriptorScripts.defineArray,node]
  dsimp only [Bind.bind,Option.bind]
  rw [length]
  dsimp only [Bind.bind,Option.bind]
  rw [ite_eq_left rfl,DescriptorScripts.changeArrayLength,value]
  dsimp only [ArrayScripts.primitiveNumber,Bind.bind,Option.bind,Pure.pure]
  rw [fromNumber,size]
  rfl

theorem blocked {h t : Store} {d : Objects.Properties.Fields} {i o old n x provisionalObject}
    (child : i ≠ arrayProto) (node : h.node i = some o) (length : lengthOf o = some (old,true))
    (value : d.value = some (.primitive (.number x))) (size : asLength x = some n)
    (less : n < old)
    (allowed : Objects.Properties.Applied o Assign.lengthKey (provisional d n) provisionalObject)
    (failed : DescriptorScripts.defineArray h i Assign.lengthKey d = some (.normal false,t)) :
    t.node arrayProto = h.node arrayProto ∧
    ∃ next front q back desc j, t.node i = some next ∧
      deletions o n = front ++ q :: back ∧ q.arrayIndex = some j ∧ n ≤ j ∧
      (eraseAll (withLength o n true) front).own q = some desc ∧ desc.configurable = false ∧
      next = closeLength d (withLength (eraseAll (withLength o n true) front) (j+1) true) ∧
      lengthOf next = some (j+1,d.writable.getD true) := by
  rw [numeric node length value size] at failed
  cases down : changeSize o old true d n with
  | mk ok after =>
    rw [down] at failed
    cases ok with
    | true => cases failed
    | false =>
      cases failed
      obtain ⟨front,key,tail,desc,j,trace⟩ := shrink_blocked less allowed down
      exact ⟨Heap.node_setNode_other h (Ne.symm child) after,after,front,key,tail,desc,j,
        Heap.node_setNode node after,trace⟩

end JsProof.Test262.ArrayShadow
