import Test262PropertyHelper

/-! propertyHelper.js on enumerable, writable, configurable own data
properties of ordinary records. Verification includes the destructive
writability and deletion checks when no restore option was supplied. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CopyScripts
open Objects

variable {S : Type}

def probe (h : Heap S) (i : ObjectId) (o : Object) (k : Key)
    (old trial : Objects.Value) : Heap S :=
  let changed := o.put k (.fresh trial)
  let restored := changed.put k (.fresh old)
  let ready := (h.setNode i changed).setNode i restored
  ready.setNode i (restored.erase k)

def verify (h : Heap S) (i : ObjectId) (name : List Nat)
    (old trial : Objects.Value) : Option (Heap S) := do
  let o ← h.node i
  let k := Key.string name
  if o.own k = some (.fresh old) then return probe h i o k old trial
  else none

def Probed (call : Calls S) (h : Heap S) (i : ObjectId) (k : Key) (old trial : Objects.Value)
    (after : Heap S) : Prop :=
  ∃ o ready restored final, h.node i = some o ∧ o.own k = some (.fresh old) ∧
    Get call h i k (.object i) 1 (.normal old,h) ∧ Properties.Enumerates h i k ∧
    Properties.WriteProbe call h i k old trial true ready ∧
    ready.node i = some restored ∧ restored.own k = some (.fresh old) ∧
    Properties.delete ready i k = some (.normal true,after) ∧
    after.node i = some final ∧ final.own k = none

variable {h after : Heap S} {i : ObjectId} {o : Object} {name : List Nat}
    {k : Key} {old trial : Objects.Value}

theorem verified_iff :
    verify h i name old trial = some after ↔
      ∃ obj, h.node i = some obj ∧ obj.own (.string name) = some (.fresh old) ∧
        after = probe h i obj (.string name) old trial := by
  unfold verify
  cases node : h.node i with
  | none =>
    constructor
    · intro no; cases no
    · rintro ⟨_,bad,_⟩; cases bad
  | some obj =>
    change (if obj.own (.string name) = some (.fresh old) then
      some (probe h i obj (.string name) old trial) else none) = some after ↔ _
    constructor
    · intro ok
      split at ok
      · next hit => exact ⟨obj,rfl,hit,(Option.some.inj ok).symm⟩
      · cases ok
    · rintro ⟨_,eq,hit,result⟩
      cases eq
      rw [ite_eq_left hit,result]

theorem verify_sound (call : Calls S) (ran : verify h i name old trial = some after) :
    Probed call h i (.string name) old trial after := by
  obtain ⟨obj,node,own,rfl⟩ := verified_iff.mp ran
  let k := Key.string name
  let written := obj.put k (.fresh trial)
  let changed := h.setNode i written
  have next : changed.node i = some written := Heap.node_setNode node _
  have hit : written.own k = some (.fresh trial) := obj.own_put _ _
  let restored := written.put k (.fresh old)
  let ready := changed.setNode i restored
  have checked : Properties.WriteProbe call h i k old trial true ready :=
    ⟨changed,trial,⟨_,.own node own,.data (.replace node own)⟩,⟨_,.own next hit,.data⟩,
      (Properties.same_iff _ _).mpr rfl,.inl ⟨rfl,⟨_,.own next hit,.data (.replace next hit)⟩⟩⟩
  have found : ready.node i = some restored := Heap.node_setNode next _
  have present : restored.own k = some (.fresh old) := written.own_put _ _
  obtain ⟨done,last,gone⟩ := Properties.delete_present found present rfl
  exact ⟨obj,ready,restored,_,node,own,⟨_,.own node own,.data⟩,.own node own rfl,checked,
    found,present,done,last,gone⟩

theorem verify_frame (ran : verify h i name old trial = some after) :
    after.extra = h.extra ∧ (∀ j, j ≠ i → after.node j = h.node j) ∧
    ∃ before final, h.node i = some before ∧ after.node i = some final ∧
      final.own (.string name) = none ∧
      ∀ q, q ≠ .string name → final.own q = before.own q := by
  obtain ⟨obj,node,_,rfl⟩ := verified_iff.mp ran
  refine ⟨rfl,?_,obj,_,node,Heap.node_setNode (Heap.node_setNode (Heap.node_setNode node _) _) _,
    Object.own_erase _ _,?_⟩
  · intro j diff
    unfold probe
    rw [Heap.node_setNode_other _ diff,Heap.node_setNode_other _ diff,Heap.node_setNode_other _ diff]
  · intro q diff
    rw [Object.own_erase_other _ diff,Object.own_put_other _ diff,Object.own_put_other _ diff]

end JsProof.Test262.CopyScripts
