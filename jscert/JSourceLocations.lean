import JSourcePlaces
import JConcrete

/-! Injection for the source location sum. All 82 source preallocations
are representable. Exactly the original 74 resolve via JInitial.pre.
The other eight never stand for an initialized object in this bridge. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

theorem placementIndex (p : Prealloc) :
    (preNames ++ reservedNames).idxOf (placement p).2 = (placement p).1 := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp (projection p).2
  rw [← eq]
  exact distinctNames.idxOf_getElem _ lt

theorem placementBound (p : Prealloc) : (placement p).1 < 82 := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp (projection p).2
  exact lt

theorem placementDistinct {a b : Prealloc} (eq : (placement a).1 = (placement b).1) :
    a = b := by
  have ea := (projection a).1
  rw [eq,(projection b).1] at ea
  exact (Option.some.inj ea).symm

theorem preallocAvailable (p : Prealloc) : (placement p).2 ∈ preNames ↔ (placement p).1 < 74 := by
  have h := placementIndex p
  rw [List.idxOf_append] at h
  rw [← nameCounts.1]
  constructor
  · intro member
    rw [ite_eq_left member] at h
    exact h ▸ List.idxOf_lt_length_iff.mpr member
  · intro lt
    by_cases known : (placement p).2 ∈ preNames
    · exact known
    · rw [ite_eq_right known] at h
      omega

theorem preallocLookup (p : Prealloc) :
    pre (placement p).2 =
      if (placement p).1 < 74 then loc (placement p).1 else .fault (placement p).2 := by
  have idx := placementIndex p
  rw [List.idxOf_append] at idx
  unfold pre
  by_cases known : (placement p).2 ∈ preNames
  · rw [ite_eq_left known] at idx
    rw [idx,nameCounts.1]
  · have miss := mt (preallocAvailable p).mpr known
    rw [ite_eq_right miss]
    exact ite_eq_right (mt List.idxOf_lt_length_iff.mp known)

def address : Location → Nat
  | .object_loc_normal n => n + 65536
  | .object_loc_prealloc p => (placement p).1

theorem addressInjective {a b : Location} (eq : address a = address b) : a = b := by
  cases a <;> cases b <;> simp only [address] at eq
  · exact congrArg _ (Nat.add_right_cancel eq)
  · rename_i n p
    have := placementBound p
    omega
  · rename_i p n
    have := placementBound p
    omega
  · exact congrArg _ (placementDistinct eq)

theorem addressFresh {x : Location} {next : Nat}
    (allocated : ∀ n, x = .object_loc_normal n → n < next) :
    address x ≠ address (.object_loc_normal next) := by
  intro eq
  exact Nat.lt_irrefl next (allocated next (addressInjective eq))

set_option backward.match.sparseCases true in
/-- One actual JStore allocation. The same injection remains valid on
old locations and on the newly allocated address. -/
theorem allocationExtends (st obj : T) (n : Nat)
    (cursor : st.atN 2 = .z n) :
    heapOps "object_alloc" [st,obj] =
      some (pair (loc (address (.object_loc_normal n)))
        (store (st.replaceAt 2 (.z (n+1))) (loc (address (.object_loc_normal n))) obj)) := by
  change (do
    let .z i := st.atN 2 | none
    let l := loc (i.toNat + 65536)
    return pair l (store (st.replaceAt 2 (.z (i+1))) l obj)) = _
  rw [cursor]
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.placementIndex
#print axioms JsProof.JSCert.Source.placementBound
#print axioms JsProof.JSCert.Source.placementDistinct
#print axioms JsProof.JSCert.Source.preallocAvailable
#print axioms JsProof.JSCert.Source.preallocLookup
#print axioms JsProof.JSCert.Source.addressInjective
#print axioms JsProof.JSCert.Source.addressFresh
#print axioms JsProof.JSCert.Source.allocationExtends
