import Test262ErrorCauseInstall
import ObjectDelete
import ObjectForInExact
import Test262ErrorAbruptMessage

/-!
A full propertyHelper.js probe for the non-numeric value shapes in these clients. The helper checks the descriptor and visibility, writes a distinct trial, reads back, restores and deletes. No other object changes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorCause
open JsProof.Values JsProof.Objects
open Objects.ErrorText (messageKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorFamily (Family)

variable {S : Type} {h : Heap S}

def trial (v : V) :=
  if v = text (ascii "unlikelyValue") then text (ascii "unlikelyValue2")
  else text (ascii "unlikelyValue")

theorem distinct (v : V) : trial v ≠ v := by
  intro eq
  rw [trial] at eq
  split at eq
  next yes =>
    have impossible := eq.trans yes
    cases impossible
  next no => exact no eq.symm

def Changed (h t : Heap S) (i : ObjectId) :=
  t.nodes.length = h.nodes.length ∧ t.extra = h.extra ∧
    ∀ j, j ≠ i → t.node j = h.node j

theorem Changed.refl (h : Heap S) (i : ObjectId) : Changed h h i :=
  ⟨rfl,rfl,fun _ _ => rfl⟩

theorem Changed.trans {t u : Heap S} (a : Changed h t i) (b : Changed t u i) : Changed h u i :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,fun _ ne => (b.2.2 _ ne).trans (a.2.2 _ ne)⟩

theorem changed (h : Heap S) (i : ObjectId) (o : Object) : Changed h (h.setNode i o) i :=
  ⟨by change (h.nodes.set i o).length = _;rw [List.length_set],rfl,fun _ ne => Heap.node_setNode_other _ ne _⟩

def Invisible (h : Heap S) (i : ObjectId) (s : Text) :=
  ∀ fuel keys t, ForIn.run ForIn.still fuel h (ForIn.start i) = some (keys,t) → s ∉ keys

theorem hidden_invisible {o : Object} (node : h.node i = some o)
    (desc : o.own (.string s) = some (hidden v)) : Invisible h i s := by
  intro fuel keys t done seen
  obtain ⟨_,_,d,found,show_⟩ := ((ForIn.enumeration done).2.2 _).mp seen
  cases found with
  | own present actual =>
    cases Option.some.inj (node.symm.trans present)
    cases Option.some.inj (actual.symm.trans desc)
    cases show_
  | parent present miss _ _ =>
    cases Option.some.inj (node.symm.trans present)
    rw [desc] at miss;cases miss

def Probe (call : Calls S) (h : Heap S) (i : ObjectId) (s : Text) (v : V) (t : Heap S) :=
  let k := Key.string s
  (∃ o, h.node i = some o ∧ o.own k = some (hidden v)) ∧
  Get call h i k (.object i) 1 (.normal v,h) ∧ Invisible h i s ∧ trial v ≠ v ∧
  ∃ a b, Set call h i k (trial v) (.object i) 1 (.normal true,a) ∧
    Get call a i k (.object i) 1 (.normal (trial v),a) ∧
    Set call a i k v (.object i) 1 (.normal true,b) ∧
    Get call b i k (.object i) 1 (.normal v,b) ∧
    Deletion.Removed b i k (.normal true,t) ∧
    (∃ o, t.node i = some o ∧ o.own k = none) ∧ Changed h t i

theorem probe {o : Object} (call : Calls S) (node : h.node i = some o)
    (desc : o.own (.string s) = some (hidden v)) :
    ∃ t, Probe call h i s v t := by
  let k := Key.string s
  let first := o.put k (hidden (trial v))
  let second := first.put k (hidden v)
  let a := h.setNode i first
  let b := a.setNode i second
  have hit : a.node i = some first := Heap.node_setNode node _
  have slot : first.own k = some (hidden (trial v)) := Object.own_put _ _ _
  have restored : b.node i = some second := Heap.node_setNode hit _
  have value : second.own k = some (hidden v) := Object.own_put _ _ _
  refine ⟨b.setNode i (second.erase k),⟨o,node,desc⟩,⟨_,.own node desc,.data⟩,
    hidden_invisible node desc,distinct _,a,b,
    ⟨_,.own node desc,.data (.replace node desc)⟩,⟨_,.own hit slot,.data⟩,
    ⟨_,.own hit slot,.data (.replace hit slot)⟩,⟨_,.own restored value,.data⟩,
    .erase restored value rfl,⟨_,Heap.node_setNode restored _,Object.own_erase _ _⟩,?_⟩
  exact ((changed h i first).trans (changed a i second)).trans (changed b i (second.erase k))

end JsProof.Test262.ErrorCause
