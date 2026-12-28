import ObjectRegExpGroupFrame

/-! RegExpBuiltinExec step 35. Commit both completed containers,
then expose the array via a fresh indices property on the match.
The group dictionaries share the same key order even when the
selected branch first encountered a different name. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpGroupPositions
open Values (Text)
open RegExpIndices (key)
open RegExpUnit (groupsKey)
open RegExpNames (Names)
open RegExpTracks (Hit Extend)

variable {S : Type} {h t : Heap S} {y : Pending S}

def finish (n i : Nat) (o : Object) (z : Pending S) :=
  ((z.heap.setNode n z.array).setNode (n+1) z.groups).setNode i (o.put key (.fresh (.object n)))

def attach : Extend S := fun proto s ns a i h => do
  if RegExpNames.hasNames ns && ns.length + 1 < Arrays.maxLength then
    let o ← h.node i
    if o.extensible && (o.own key).isNone then
      let x ← add proto s (initial proto (ns.length+1) h) 0 none (some a.whole)
      let z ← fill proto s a.stop ns 1 x
      return finish h.nodes.length i o z
  none

structure Attached (proto : ObjectId) (s : Text) (ns : Names) (a : Hit) (i : ObjectId)
    (h t : Heap S) : Prop where
  named : RegExpNames.hasNames ns = true
  steps : ∃ o z, h.node i = some o ∧ o.extensible = true ∧ o.own key = none ∧
    Populated proto s ns a h z ∧ t = finish h.nodes.length i o z

theorem attached_iff : attach proto s ns a i h = some t ↔ Attached proto s ns a i h t := by
  constructor
  · intro ok
    unfold attach at ok
    split at ok
    next valid =>
      obtain ⟨names,small⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨o,old,more⟩ := Assign.bind_some_iff.mp ok
      split at more
      next fresh =>
        obtain ⟨ext,missing⟩ := Bool.and_eq_true_iff.mp fresh
        obtain ⟨x,first,rest⟩ := Assign.bind_some_iff.mp more
        obtain ⟨z,built,done⟩ := Assign.bind_some_iff.mp rest
        cases done
        obtain ⟨v,pair⟩ := add_iff.mp first
        refine ⟨names,o,z,old,ext,?_,⟨of_decide_eq_true small,v,x,pair,fill_iff.mp built⟩,rfl⟩
        cases found : o.own key with
        | none => rfl
        | some => rw [found] at missing;cases missing
      next => cases more
    next => cases ok
  · intro ok
    obtain ⟨o,z,old,ext,missing,pop,final⟩ := ok.steps
    obtain ⟨v,x,entry,filled⟩ := pop.whole
    rw [attach,ok.named,decide_eq_true pop.small,old]
    dsimp only [Bind.bind,Option.bind,Bool.and_self,ite_true]
    rw [ext,missing,add_iff.mpr ⟨v,entry⟩]
    dsimp only [Option.isNone,Bind.bind,Option.bind,Bool.and_self,ite_true]
    rw [fill_iff.mpr filled,final]
    rfl

theorem Attached.visible (done : Attached proto s ns a i h t) :
    let n := h.nodes.length
    ∃ o arr groups, h.node i = some o ∧ t.node i = some (o.put key (.fresh (.object n))) ∧
      t.node n = some arr ∧ arr.own groupsKey = some (.fresh (.object (n+1))) ∧
      t.node (n+1) = some groups ∧ groups.prototype = none ∧
      groups.creationOrder = order ns [] ∧
      groups.ownKeys = (RegExpNames.groups (a.view s).stop ns).ownKeys := by
  obtain ⟨o,z,old,_,_,pop,final⟩ := done.steps
  obtain ⟨null,ord,keys,link⟩ := pop.shape
  let n := h.nodes.length
  have lo : i < n := Heap.node_lt old
  have left := Nat.ne_of_lt lo
  have right := Nat.ne_of_lt (Nat.lt_succ_of_lt lo)
  have distinct := Nat.ne_of_lt (Nat.lt_succ_self n)
  have frame : z.heap.node i = some o :=
    pop.frame (Heap.allocate_preserves (Heap.allocate_preserves old _) _)
  have reservedA := pop.frame (reserved proto (ns.length+1) h).1
  have reservedG := pop.frame (reserved proto (ns.length+1) h).2.1
  refine ⟨o,z.array,z.groups,old,?_,?_,link,?_,null,ord,keys⟩
  · rw [final,finish]
    apply Heap.node_setNode (old := o)
    rw [Heap.node_setNode_other _ right,Heap.node_setNode_other _ left,frame]
  · rw [final,finish,Heap.node_setNode_other _ left.symm,Heap.node_setNode_other _ distinct]
    exact Heap.node_setNode reservedA _
  · rw [final,finish,Heap.node_setNode_other _ right.symm]
    apply Heap.node_setNode (old := {})
    rw [Heap.node_setNode_other _ distinct.symm];exact reservedG

theorem Attached.frame (done : Attached proto s ns a i h t) (old : h.node j = some u)
    (distinct : j ≠ i) : t.node j = some u := by
  obtain ⟨o,z,_,_,_,pop,final⟩ := done.steps
  have lo := Heap.node_lt old
  rw [final,finish,Heap.node_setNode_other _ distinct,
    Heap.node_setNode_other _ (Nat.ne_of_lt (Nat.lt_succ_of_lt lo)),
    Heap.node_setNode_other _ (Nat.ne_of_lt lo)]
  exact pop.frame (Heap.allocate_preserves (Heap.allocate_preserves old _) _)

end JsProof.Objects.RegExpGroupPositions
