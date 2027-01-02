import JModelArrayIndexLayout

/-!
Compute both actual descriptors from the two fresh descriptor objects.
In particular the value present on the prototype is not used to fill
an omitted own value, and the inherited getter cannot replace either
of the new own accessor functions.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
namespace JsProof.JSCert.Registered.IndexLayout
open Test262 Objects Objects.Arrays
open ArrayLengthRestore (Memory)
open ArrayPrototypePair (initial hooks)
open Assign (indexKey lengthKey)
open ArrayIndexVM (Installed)
variable {access : Bool} {v i : Nat} {h : Memory}

def inherited (access : Bool) (v : Nat) : Properties.Fields :=
  if access then {getter:=some (some 7),configurable:=some true}
  else {value:=some (Barrier.value v),configurable:=some true}

def localFields (access : Bool) : Properties.Fields :=
  if access then {getter:=some (some 8),setter:=some (some 9),configurable:=some false}
  else {configurable:=some false}

theorem parent_source (access : Bool) (v i : Nat) :
    IndexEntry.read hooks 4 (initial access v) (indexKey i) (.descriptor 2) =
      some (inherited access v,initial access v) := by
  cases access <;> rfl

theorem own_source (access : Bool) (v i : Nat) (o : Object) :
    let t := (initial access v).setNode 6 o
    IndexEntry.read hooks 4 t (indexKey i) (.descriptor 3) = some (localFields access,t) := by
  cases access <;> rfl

theorem empty_index {proto : Option ObjectId} {i : Nat} {k : Key} (idx : k.arrayIndex = some i) :
    (build proto 0 []).own k = none := by
  change (if k = lengthKey then some (lengthDesc 0 true) else none) = none
  exact ite_eq_right (index_ne_length idx)

theorem descriptors (ok : Setup access v i h) :
    ∃ parent target, h.node 6 = some parent ∧ h.node 1 = some target ∧
      parent.own (indexKey i) = some (inherited access v).complete ∧
      target.own (indexKey i) = some (localFields access).complete := by
  obtain ⟨t,base,own⟩ := ok
  obtain ⟨j,first,u,o,n,w,parent,a,idx,read,node,_,allowed,hp,pk,_,_,rfl⟩ :=
    ArrayIndexVM.final base
  have got := IndexEntry.read_iff.mpr (ArrayIndexVM.source_iff.mp read)
  rw [parent_source] at got
  cases got
  change some (build (some 0) 0 []) = some o at node
  cases node
  rw [empty_index idx] at allowed
  have same : (inherited access v).complete = a := allowed.2.2
  obtain ⟨_,second,t',current,_,_,target,b,_,read',node',_,allowed',_,tk,_,_,rfl⟩ :=
    ArrayIndexVM.final own
  have secondRead := IndexEntry.read_iff.mpr (ArrayIndexVM.source_iff.mp read')
  rw [own_source] at secondRead
  cases secondRead
  change some (build (some 6) 0 []) = some current at node'
  cases node'
  rw [empty_index idx] at allowed'
  have equal : (localFields access).complete = b := allowed'.2.2
  refine ⟨parent,target,?_,?_,pk.trans (congrArg some same.symm),tk.trans (congrArg some equal.symm)⟩
  · rw [Heap.node_setNode_other _ (show 6 ≠ 1 by decide)]
    exact hp
  · rfl

end JsProof.JSCert.Registered.IndexLayout
