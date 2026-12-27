import Test262PromiseSurfaceProbe

/-!
Arbitrary ordinary stores and arbitrary eligible fields. A successful trial write is reverted to its entire previous descriptor. The final deletion changes only the requested own property. An enumerable own string is also visible to for-in.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface
open Objects (ObjectId Object Key Descriptor Heap Get Set)
open GeneratorMeta (Store poisonCall writeCheck deleteCheck)
open Async (bind_some)

theorem restored_data {h ready : Store} {i : ObjectId} {o : Object} {k : Key}
    {w e : Bool} {old : V}
    (node : h.node i = some o) (own : o.own k = some (.data old w e true))
    (ok : writeCheck h i k old w = some ready) :
    Local h ready i k ∧ ∃ b, ready.node i = some b ∧ b.own k = some (.data old w e true) := by
  obtain ⟨trial,a,b,seen,accepted,_,_,first,read,_,last⟩ := GeneratorMeta.testedWrite ok
  cases w with
  | false =>
    have denied : Set poisonCall h i k trial (.object i) 1 (.normal false,h) :=
      ⟨_,.own node own,.readonly⟩
    cases first.deterministic denied
    have lookup : Get poisonCall h i k (.object i) 1 (.normal old,h) :=
      ⟨_,.own node own,.data⟩
    cases read.deterministic lookup
    change ready = h at last
    cases last
    exact ⟨.still ..,_,node,own⟩
  | true =>
    let d := Descriptor.data trial true e true
    let changed := h.setNode i (o.put k d)
    have written : Set poisonCall h i k trial (.object i) 1 (.normal true,changed) :=
      ⟨_,.own node own,.data (.replace node own)⟩
    have called : a = changed := congrArg Prod.snd (first.deterministic written)
    subst a
    have hit : changed.node i = some (o.put k d) := Heap.node_setNode node _
    have prop := o.own_put k d
    have lookup : Get poisonCall changed i k (.object i) 1 (.normal trial,changed) :=
      ⟨_,.own hit prop,.data⟩
    have seenAgain : b = changed := congrArg Prod.snd (read.deterministic lookup)
    subst b
    let prior := Descriptor.data old true e true
    let restore := changed.setNode i ((o.put k d).put k prior)
    have writtenAgain : Set poisonCall changed i k old (.object i) 1 (.normal true,restore) :=
      ⟨_,.own hit prop,.data (.replace hit prop)⟩
    change Set poisonCall changed i k old (.object i) 1 (.normal true,ready) at last
    have eq : ready = restore := congrArg Prod.snd (last.deterministic writtenAgain)
    subst ready
    exact ⟨(Local.update d node).trans (Local.update prior hit),_,Heap.node_setNode hit _,
      Object.own_put ..⟩

structure Removed (h t : Store) (i : ObjectId) (k : Key) : Prop where
  restricted : Local h t i k
  gone : ∃ final, t.node i = some final ∧ final.own k = none

theorem removed {h t : Store} {i : ObjectId} {k : Key} {o : Object} {d : Descriptor}
    (hit : h.node i = some o) (own : o.own k = some d) (config : d.configurable = true)
    (ok : deleteCheck h i k true = some t) :
    Properties.delete h i k = some (.normal true,t) ∧ Removed h t i k := by
  obtain ⟨_,_,del,_,_⟩ := GeneratorMeta.deleteChecked ok
  obtain ⟨step,after,gone⟩ := Properties.delete_present hit own config
  cases Option.some.inj (del.symm.trans step)
  exact ⟨step,Local.remove hit,_,after,gone⟩

theorem listed {h : Store} {i : ObjectId} {k : Key} {o : Object} {w e : Bool} {v : V}
    (hit : h.node i = some o) (own : o.own k = some (.data v w e true))
    (ok : visible k e = true) : Properties.Enumerates h i k ↔ e = true := by
  cases e with
  | false =>
    exact ⟨fun proof => (Properties.hidden hit own proof).elim,fun eq => nomatch eq⟩
  | true =>
    cases k with
    | symbol => cases ok
    | string => exact ⟨fun _ => rfl,fun _ => .own hit own rfl⟩

structure Verified (h t : Store) (i : ObjectId) (k : Key) (spec : Spec) : Prop where
  removed : Removed h t i k
  observations : ∃ o old w e ready restored,
    h.node i = some o ∧ o.own k = some (.data old w e true) ∧
    spec.matches old w e = true ∧ Get access h i k (.object i) 1 (.normal old,h) ∧
    (Properties.Enumerates h i k ↔ e = true) ∧
    GeneratorMeta.TestedWrite h i k old w ready ∧
    ready.node i = some restored ∧ restored.own k = some (.data old w e true) ∧
    Properties.delete ready i k = some (.normal true,t)

theorem data_effect {h t : Store} {i : ObjectId} {k : Key} {spec : Spec}
    (ok : data h i k spec = some t) : Verified h t i k spec := by
  unfold data at ok
  obtain ⟨o,hit,ok⟩ := bind_some ok
  obtain ⟨d,own,ok⟩ := bind_some ok
  cases d with
  | accessor => cases ok
  | data old w e c =>
    cases c with
    | false => cases ok
    | true =>
      obtain ⟨_,yes,ok⟩ := bind_some ok
      have checked := GeneratorMeta.guarded yes
      rw [Bool.and_eq_true] at checked
      obtain ⟨look,agrees⟩ := checked
      obtain ⟨ready,write,del⟩ := bind_some ok
      obtain ⟨locality,b,node,slot⟩ := restored_data hit own write
      obtain ⟨gone,after⟩ := removed node slot rfl del
      exact ⟨⟨locality.trans after.restricted,after.gone⟩,o,old,w,e,ready,b,
        hit,own,agrees,⟨_,.own hit own,.data⟩,listed hit own look,
        GeneratorMeta.testedWrite write,node,slot,gone⟩

end JsProof.Test262.PromiseSurface
