import FlowPropertiesSteps

/-! A successful trial restores the entire incoming heap, even when the
    holder has other entries or state. The only persistent edit is the
    final deletion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false

namespace JsProof.Test262.PropertyComposition
open JsProof.Objects Properties
open Flow.ObjectEffect (lift normal inspect require normal_iff inspect_iff require_iff)
open Flow (Runs)

variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit}
  {call : Calls S} {h t u : Heap S} {i : ObjectId} {k : Key}
  {old trial : Objects.Value} {w : Bool} {o : Object}

private def prepend (q : Key) (d : Descriptor) (o : Object) : Object :=
  { o with properties := (q,d) :: o.properties }

private theorem first {q : Key} {d : Descriptor} :
    (prepend q d o).own k = if k = q then some d else o.own k := rfl

private theorem update {q : Key} {d a : Descriptor} :
    (prepend q d o).put k a =
      if k = q then prepend q a o else prepend q d (o.put k a) := by
  change { o with properties := if k = q then (q,a)::o.properties
    else (q,d)::(o.put k a).properties } = _
  split <;> rfl

theorem restore_entry {d : Descriptor} (entry : o.own k = some d) (a : Descriptor) :
    (o.put k a).put k d = o := by
  obtain ⟨p,e,fields⟩ := o
  induction fields with
  | nil => cases entry
  | cons pair fields ih =>
    obtain ⟨q,v⟩ := pair
    let rest : Object := ⟨p,e,fields⟩
    change (prepend q v rest).own k = _ at entry
    change ((prepend q v rest).put k a).put k d = prepend q v rest
    rw [first] at entry
    by_cases eq : k = q
    · rw [ite_eq_left eq] at entry
      cases entry
      rw [update,ite_eq_left eq,update,ite_eq_left eq]
    · rw [ite_eq_right eq] at entry
      rw [update,ite_eq_right eq,update,ite_eq_right eq]
      exact congrArg (prepend q v) (ih entry)

theorem unchanged (node : h.node i = some o) :
    h.setNode i o = h := by
  obtain ⟨nodes,state⟩ := h
  change Heap.mk (nodes.set i o) state = _
  suffices nodes.set i o = nodes by rw [this]
  induction nodes generalizing i with
  | nil => cases i <;> rfl
  | cons obj nodes ih =>
    cases i with
    | zero =>
      change some obj = some o at node
      cases node
      rfl
    | succ i =>
      exact congrArg (List.cons obj) (ih (i:=i) node)

theorem restored (node : h.node i = some o)
    (own : o.own k = some (.data old w false true))
    (steps : WriteProbe call h i k old trial w t) : t = h := by
  obtain ⟨changed,_,put,_,_,back⟩ := steps
  rcases back with ⟨rfl,revertWrite⟩ | ⟨rfl,rfl⟩
  · let d := Descriptor.data trial true false true
    let a := Descriptor.data old true false true
    have edit : Objects.Set call h i k trial (.object i) 1
        (.normal true,h.setNode i (o.put k d)) :=
      ⟨_,.own node own,.data (.replace node own)⟩
    cases put.deterministic edit
    have ready := Heap.node_setNode node (o.put k d)
    have field := o.own_put k d
    have back : Objects.Set call _ i k old (.object i) 1
        (.normal true,(h.setNode i (o.put k d)).setNode i ((o.put k d).put k a)) :=
      ⟨_,.own ready field,.data (.replace ready field)⟩
    cases revertWrite.deterministic back
    rw [restore_entry own d]
    have twice : (h.setNode i (o.put k d)).setNode i o = h.setNode i o := by
      unfold Heap.setNode
      dsimp only
      rw [List.set_set]
    exact twice.trans (unchanged node)
  · have denied : Objects.Set call h i k trial (.object i) 1 (.normal false,h) :=
      ⟨_,.own node own,.readonly⟩
    exact congrArg Prod.snd (put.deterministic denied)

theorem final_heap (run : Probed call h i k old trial w t) :
    ∃ obj, h.node i = some obj ∧ obj.own k = some (.data old w false true) ∧
      t = h.setNode i (obj.erase k) := by
  obtain ⟨obj,_,_,_,node,own,_,_,trialRun,_,_,deleted,_⟩ := run
  cases restored node own trialRun
  have expected := (delete_present node own rfl).1
  exact ⟨obj,node,own,congrArg Prod.snd (Option.some.inj (deleted.symm.trans expected))⟩

end JsProof.Test262.PropertyComposition

#print axioms JsProof.Test262.PropertyComposition.restore_entry
#print axioms JsProof.Test262.PropertyComposition.unchanged
#print axioms JsProof.Test262.PropertyComposition.restored
#print axioms JsProof.Test262.PropertyComposition.final_heap
