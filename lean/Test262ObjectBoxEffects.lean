import Test262ObjectBoxClaims

/-!
Read-after-write through an alias of a dense array. The statement acts
on the same object id. A Number sum or product carries the actual exact
dyadic numerators and the rounding certificate for the chosen result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ObjectBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {h t : World} {v : V} {x : String}

theorem changed {o after : Object} {n : Nat} {k : Key}
    (old : Arrays.lengthOf o = some (n,true)) (index : k.arrayIndex = some n)
    (missing : o.own k = none)
    (ok : Arrays.writeElement o n true k v = (true,after)) :
    after.own k = some (.fresh v) ∧ Arrays.lengthOf after = some (n+1,true) := by
  have length := Arrays.write_length (Arrays.index_ne_length index) old ok
  rw [ite_eq_left (Arrays.eligible_iff.mpr ⟨n,index,Nat.le_refl _⟩),index] at length
  refine ⟨?_,length⟩
  obtain ⟨d,replace,_⟩ := Arrays.write_changed ok
  rw [Arrays.write_readback ok,Object.replacement,missing]
  rw [Object.replacement,missing] at replace
  cases openObject : o.extensible with
  | true => rfl
  | false => rw [openObject] at replace; cases replace

theorem Step.alias_write (ok : Step h (.push x v) t) :
    ∃ i n o after, lookup h x = some (.object i) ∧ h.node i = some o ∧
      Arrays.lengthOf o = some (n,true) ∧ t.node i = some after ∧
      after.own (Assign.indexKey n) = some (.fresh v) ∧
      Arrays.lengthOf after = some (n+1,true) ∧ ∀ y, lookup t y = lookup h y := by
  change push h x v = some t at ok
  rw [push] at ok
  obtain ⟨receiver,source,ok⟩ := unpack ok
  cases receiver with
  | primitive _ | symbol _ => cases ok
  | object i =>
    obtain ⟨_,_,ok⟩ := unpack ok
    obtain ⟨o,node,ok⟩ := unpack ok
    obtain ⟨⟨n,w⟩,old,ok⟩ := unpack ok
    cases w with
    | false => cases ok
    | true =>
      obtain ⟨_,_,ok⟩ := unpack ok
      obtain ⟨_,keyOk,ok⟩ := unpack ok
      obtain ⟨index,absent⟩ := Bool.and_eq_true_iff.mp (guarded keyOk)
      have keyIndex : (Assign.indexKey n).arrayIndex = some n := of_decide_eq_true index
      have missing : o.own (Assign.indexKey n) = none := by
        cases present : o.own (Assign.indexKey n) with
        | none => rfl
        | some d => rw [present] at absent; cases absent
      cases wrote : Arrays.writeElement o n true (Assign.indexKey n) v with
      | mk committed after =>
        rw [wrote] at ok
        cases committed with
        | false => cases ok
        | true =>
          cases ok
          obtain ⟨readback,length⟩ := changed old keyIndex missing wrote
          exact ⟨i,n,o,after,source,node,old,Heap.node_setNode node after,readback,length,
            fun _ => rfl⟩

theorem sum_rounded {a b result : Number} (ok : numeric false a b = some result) :
    ∃ x y, NumberOps.numerator (.number a) = some x ∧
      NumberOps.numerator (.number b) = some y ∧ Decimal.Rounded
        (decide (x+y < 0) || ((x+y).natAbs == 0 && sign a && sign b)) (x+y).natAbs NumberOps.scale result := by
  rw [numeric] at ok
  obtain ⟨x,left,ok⟩ := unpack ok
  obtain ⟨y,right,ok⟩ := unpack ok
  exact ⟨x,y,left,right,(Decimal.ofRatio_iff _ _ _ _).mp ok⟩

theorem product_rounded {a b result : Number} (ok : numeric true a b = some result) :
    ∃ x y, NumberOps.numerator (.number a) = some x ∧
      NumberOps.numerator (.number b) = some y ∧ Decimal.Rounded
        (sign a != sign b) (x.natAbs * y.natAbs) (NumberOps.scale * NumberOps.scale) result := by
  rw [numeric] at ok
  obtain ⟨x,left,ok⟩ := unpack ok
  obtain ⟨y,right,ok⟩ := unpack ok
  rw [ite_eq_left (Eq.refl true)] at ok
  exact ⟨x,y,left,right,(Decimal.ofRatio_iff _ _ _ _).mp ok⟩
end JsProof.Test262.ObjectBox
