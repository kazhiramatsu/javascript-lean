import Test262ErrorRenderRealm
import Test262ErrorFamilyRealm
import ObjectDelete
import ObjectForInExact

/-!
The descriptor of the constructor's prototype property is fixed. These properties hold for any ordinary heap with the same slot, even if unrelated inherited keys become visible during a stable walk.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorPrototype
open JsProof.Values JsProof.Objects
open Objects.Conversion (toStringKey valueOfKey)
open GlobalVisibility (ascii varKey)
open ErrorRender (tags text ownsData create)
open ErrorFamily (Family)

abbrev V := Objects.Value
def prototype := varKey "prototype"

structure Fixed (h : Heap S) (i : ObjectId) (v : V) : Prop where
  protectedSlot : ∃ o, h.node i = some o ∧ o.own prototype = some (.data v false false false)

theorem fixed (f : Family) : Fixed ErrorFamily.initial f.ctor (.object f.proto) := by
  refine ⟨f.constructorObject,?_,?_⟩ <;> cases f <;> rfl

theorem Fixed.get {h : Heap S} (slot : Fixed h i v) (call : Calls S) :
    Get call h i prototype (.object i) 1 (.normal v,h) := by
  obtain ⟨o,node,own⟩ := slot.protectedSlot
  exact ⟨_,.own node own,.data⟩

theorem Fixed.refuses {h : Heap S} (slot : Fixed h i v) (call : Calls S) (trial : V) :
    Objects.Set call h i prototype trial (.object i) 1 (.normal false,h) ∧
    Get call h i prototype (.object i) 1 (.normal v,h) := by
  obtain ⟨o,node,own⟩ := slot.protectedSlot
  exact ⟨⟨_,.own node own,.readonly⟩,slot.get call⟩

theorem Fixed.keeps {h : Heap S} (slot : Fixed h i v) (strict : Bool) :
    Deletion.Removed h i prototype (.normal false,h) ∧
    (Deletion.remove h i prototype).map (Deletion.enforce strict) =
      some (if strict then .typeError else .normal false,h) := by
  obtain ⟨o,node,own⟩ := slot.protectedSlot
  have del : Deletion.Removed h i prototype (.normal false,h) := .locked node own rfl
  exact ⟨del,by rw [Deletion.remove_iff.mpr del];rfl⟩

theorem Fixed.hidden {h t : Heap S} (slot : Fixed h i v)
    (done : ForIn.run ForIn.still n h (ForIn.start i) = some (keys,t)) :
    ascii "prototype" ∉ keys := by
  obtain ⟨o,node,own⟩ := slot.protectedSlot
  intro found
  obtain ⟨m,owner,d,lookup,visible⟩ := ((ForIn.enumeration done).2.2 _).mp found
  change Search h i prototype m (some ⟨owner,d⟩) at lookup
  cases lookup with
  | own present desc =>
    cases Option.some.inj (node.symm.trans present)
    cases Option.some.inj (desc.symm.trans own)
    cases visible
  | parent present absent _ _ =>
    cases Option.some.inj (node.symm.trans present)
    rw [own] at absent
    cases absent

def count (needle : Text) : List Text → Nat
  | [] => 0
  | k::ks => (if needle = k then 1 else 0) + count needle ks

theorem absent_count {keys : List Text} (missing : k ∉ keys) : count k keys = 0 := by
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    have ne : k ≠ x := fun eq => missing (eq ▸ List.Mem.head xs)
    have rest : k ∉ xs := fun m => missing (.tail _ m)
    rw [count,ite_eq_right ne,ih rest]

theorem Fixed.zero {h t : Heap S} (slot : Fixed h i v)
    (done : ForIn.run ForIn.still n h (ForIn.start i) = some (keys,t)) :
    count (ascii "prototype") keys = 0 :=
  absent_count (slot.hidden done)

def enumClaim (n : Nat) :=
  let h := ErrorFamily.initial
  let f := Family.error
  Fixed h f.ctor (.object f.proto) ∧ ∃ keys,
    ForIn.run ForIn.still 24 h (ForIn.start f.ctor) = some (keys,h) ∧
    count (ascii "prototype") keys = n

theorem enumerated : enumClaim 0 :=
  ⟨fixed _,[],rfl,rfl⟩

theorem enum_zero (a : enumClaim n) : n = 0 := by
  obtain ⟨slot,keys,done,rfl⟩ := a
  exact slot.zero done

end JsProof.Test262.ErrorPrototype
