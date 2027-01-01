import FlowEffects
import FlowUpdates

/-!
A getter or setter can change the receiver. Preservation of the search
for another key follows from the actual node update. This covers all
finite paths, regardless of the owner of the property being looked up.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow
open Objects (Object Descriptor Search Found)
variable {m : Module} {h : Heap} {i j : Nat} {o : Object} {k q : Key} {d : Descriptor}
  {hit : Option Found} {fuel : Nat} {s t : World} {sys : Machine} {r : Reply}
  {v x : Val} {e c : Bool}

theorem Own.otherNode (slot : Own m h i o k d) (next : Descriptor)
    (ne : q ≠ k) {a : Object} (node : h.node j = some a) :
    ∃ b, (updateOwn h i o k next).node j = some b ∧
      b.own q = a.own q ∧ b.prototype = a.prototype := by
  by_cases same : j = i
  · subst j
    cases Option.some.inj (node.symm.trans slot.node)
    exact ⟨_,(slot.after next).node,o.own_put_other ne _,rfl⟩
  · exact ⟨_,((slot.frame next).1 j same).trans node,rfl,rfl⟩

theorem Own.keep {a : Object} {next : Descriptor}
    (slot : Own m h i o k d) (change : Descriptor)
    (ne : q ≠ k) (other : Own m h j a q next) :
    ∃ b, Own m (updateOwn h i o k change) j b q next := by
  obtain ⟨b,node,unchanged,_⟩ := slot.otherNode change ne other.node
  exact ⟨b,other.ordinary,node,unchanged.trans other.field,other.plain,other.regular⟩

theorem Own.otherSearch (slot : Own m h i o k d) (next : Descriptor)
    (ne : q ≠ k) (path : Search h j q fuel hit) :
    Search (updateOwn h i o k next) j q fuel hit := by
  induction path with
  | own node got =>
    obtain ⟨_,n,same,_⟩ := slot.otherNode next ne node
    exact .own n (same.trans got)
  | missing node no stop =>
    obtain ⟨_,n,same,parent⟩ := slot.otherNode next ne node
    exact .missing n (same.trans no) (parent.trans stop)
  | parent node no step _ ih =>
    obtain ⟨_,n,same,parent⟩ := slot.otherNode next ne node
    exact .parent n (same.trans no) (parent.trans step) (ih ne)

theorem Own.keepPath (slot : Own m h i o k d) (next : Descriptor)
    (ne : q ≠ k) (path : Search h j q h.nodes.length hit) :
    Search (updateOwn h i o k next) j q (updateOwn h i o k next).nodes.length hit := by
  rw [(slot.frame next).2.2.2.2.1]
  exact slot.otherSearch next ne path

/-- A data write to a different key preserves the position of the
first proxy, including when that position is absent. -/
theorem Own.otherParent (slot : Own m h i o k d) (next : Descriptor)
    (ne : q ≠ k) (path : Search h j q fuel hit) :
    Proxy.findParent (updateOwn h i o k next) q (fuel+1) (some j) =
      Proxy.findParent h q (fuel+1) (some j) := by
  have links (j : Nat) (q : Key) : Proxy.stops (updateOwn h i o k next) j q = Proxy.stops h j q := rfl
  induction path with
  | own node got =>
    obtain ⟨_,n,same,_⟩ := slot.otherNode next ne node
    rw [Proxy.findParent.eq_3,Proxy.findParent.eq_3 h,links,n,node]
    dsimp only
    rw [same,got]
    rfl
  | missing node no stop =>
    obtain ⟨_,n,same,parent⟩ := slot.otherNode next ne node
    rw [Proxy.findParent.eq_3,Proxy.findParent.eq_3 h,links,n,node]
    dsimp only
    rw [same,parent,stop]
    rfl
  | parent node no step _ ih =>
    obtain ⟨_,n,same,parent⟩ := slot.otherNode next ne node
    rw [Proxy.findParent.eq_3,Proxy.findParent.eq_3 h,links,n,node]
    dsimp only
    rw [same,parent,step,ih ne]

theorem Own.keepBarrier (slot : Own m h i o k d) (next : Descriptor)
    (ne : q ≠ k) (path : Search h j q h.nodes.length hit) :
    Proxy.barrier (updateOwn h i o k next) j q = Proxy.barrier h j q := by
  rw [Proxy.barrier,Proxy.barrier,(slot.frame next).2.2.2.2.1,slot.otherParent next ne path]
  rfl

theorem Runs.readReference
    (step : Runs sys (Act.readAt m i k) s r t) :
    Runs sys (Act.read m (.member (.object i) (keyValue k))) s r t := by
  change Runs sys (Act.member m (.object i) (keyValue k) (Act.readAt m)) _ _ _
  rw [Act.member,staticKey]
  exact step

theorem Runs.writeReference
    (step : Runs sys (Act.writeAt m i k v) s r t) :
    Runs sys (Act.write m (.member (.object i) (keyValue k)) v) s r t := by
  change Runs sys (Act.member m (.object i) (keyValue k) (fun i k => Act.writeAt m i k v)) _ _ _
  rw [Act.member,staticKey]
  exact step

theorem Act.stringLength {xs : Values.Text} (ok : Values.Text.Representable xs) :
    Act.stringOwn xs (key "length") = some (num xs.length) := by
  rw [Act.stringOwn,ite_eq_left (show key "length" = Objects.Assign.lengthKey from rfl)]
  exact ite_eq_left ok.2

theorem Act.stringIndex {xs : Values.Text} {pos : Nat}
    (short : xs.length ≤ Objects.Arrays.maxLength) (inside : pos < xs.length) :
    Act.stringOwn xs (Objects.Assign.indexKey pos) = some (text [xs[pos]]) := by
  have hit : Objects.StringIndex.property xs (Objects.Assign.indexKey pos) =
      some (Objects.StringIndex.data xs[pos]) :=
    (Objects.StringIndex.property_iff short).mpr ⟨pos,inside,rfl,rfl⟩
  have ne : Objects.Assign.indexKey pos ≠ Objects.Assign.lengthKey := by
    intro eq
    have index := Objects.StringIndex.index_of (Nat.lt_of_lt_of_le inside short)
    rw [eq] at index
    cases index
  rw [Act.stringOwn,ite_eq_right ne,hit]
  rfl

theorem Runs.fixedString {xs : Values.Text} (result : Act.stringOwn xs k = some x)
    (v : Val) :
    Runs sys (Act.read m (.member (text xs) (keyValue k))) s (.ok x) s ∧
    Runs sys (Act.write m (.member (text xs) (keyValue k)) v) s (.error .typeError) s := by
  rw [text,Act.read,Act.write,Act.stringMember,Act.stringMember,Act.toKey,staticKey]
  dsimp only [Act.bind,Act.pure,Plan.bind]
  rw [result]
  exact ⟨.done,.done⟩

end JsProof.Flow
