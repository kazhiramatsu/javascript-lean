import Test262ArgumentEscapeAccess

/-! Base construction reads the prototype before allocation. The function
body follows this.constructor.prototype, updates that object and returns
its own lexical binding. The proof retains the state after assignment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentEscape
open Objects DescriptorScripts

open Values

variable {h t : Store} {strict : Bool} {ns : List Nat} {s : Text} {m : Frame}
  {out : Outcome State V}

def Published (m : Frame) (s : Text) (t : Store) : Prop :=
  ∃ f p, Gets m.heap m.self ArgumentProbes.constructorKey (.object f) ∧
    Gets m.heap f prototypeKey (.object p) ∧ p ≠ m.localId ∧ Marked m.heap p s t

theorem publish_iff : publish m s = some t ↔ Published m s t := by
  constructor
  · intro ok
    obtain ⟨f,ctor,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨p,proto,more⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨different,edited⟩ := guard_then.mp more
    exact ⟨_,_,readRef_iff.mp ctor,readRef_iff.mp proto,of_decide_eq_true different,
      write_iff.mp edited⟩
  · rintro ⟨f,p,ctor,proto,different,edited⟩
    exact Assign.bind_some_iff.mpr ⟨f,readRef_iff.mpr ctor,Assign.bind_some_iff.mpr
      ⟨p,readRef_iff.mpr proto,guard_then.mpr ⟨decide_eq_true different,write_iff.mpr edited⟩⟩⟩

theorem Published.preserves (ok : Published m s t) :
    t.node m.localId = m.heap.node m.localId := by
  obtain ⟨_,_,_,_,ne,marked⟩ := ok
  exact marked.updated.2 _ (Ne.symm ne)

def Built (strict : Bool) (h : Store) (s : Text) (ns : List Nat) (out : Outcome State V) : Prop :=
  ∃ p t, Gets h ArgumentProbes.fn prototypeKey (.object p) ∧
    Published (create strict h p (values ns)) s t ∧
    out = (.normal (.object (create strict h p (values ns)).localId),t)

theorem construct_iff : construct strict h s ns = some out ↔ Built strict h s ns out := by
  constructor
  · intro ok
    obtain ⟨p,proto,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨t,published,result⟩ := Assign.bind_some_iff.mp rest
    exact ⟨p,t,readRef_iff.mp proto,publish_iff.mp published,(Option.some.inj result).symm⟩
  · rintro ⟨p,t,proto,updated,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨p,readRef_iff.mpr proto,
      Assign.bind_some_iff.mpr ⟨t,publish_iff.mpr updated,rfl⟩⟩

theorem allocated (strict : Bool) (h : Store) (p : ObjectId) (xs : List V) :
    let m := create strict h p xs
    m.self = h.nodes.length ∧ m.localId = m.self+1 ∧
      m.heap.node m.localId = some (ArgumentProbes.localObject strict xs) ∧
      m.heap.node m.self = some { prototype := some p } := by
  refine ⟨rfl,?_,Heap.node_allocate _ _,Heap.allocate_preserves (Heap.node_allocate _ _) _⟩
  change (h.nodes ++ [_]).length = h.nodes.length + 1
  rw [List.length_append]; rfl

theorem Built.escaped (ok : Built strict h s ns out) :
    out.1 = .normal (.object (h.nodes.length+1)) ∧
    out.2.node (h.nodes.length+1) = some (ArgumentProbes.localObject strict (values ns)) := by
  obtain ⟨p,t,_,written,rfl⟩ := ok
  obtain ⟨self,id,slot,_⟩ := allocated strict h p (values ns)
  have returned := written.preserves.trans slot
  rw [id,self] at returned
  exact ⟨congrArg (fun i => Completion.normal (Value.object i)) id,returned⟩

theorem Built.marker (ok : Built strict h s ns out) :
    ∃ p o e c, out.2.node p = some o ∧
      o.own markerKey = some (.data (.primitive (.text s)) true e c) ∧
      out.1 ≠ .normal (.object p) := by
  obtain ⟨_,_,_,⟨_,p,_,_,ne,written⟩,rfl⟩ := ok
  obtain ⟨o,e,c,node,own⟩ := written.updated.1
  refine ⟨p,o,e,c,node,own,?_⟩
  intro eq
  exact ne (Value.object.inj (Completion.normal.inj eq)).symm

end JsProof.Test262.ArgumentEscape
