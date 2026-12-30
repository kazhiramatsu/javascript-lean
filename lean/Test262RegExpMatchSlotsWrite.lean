import Test262RegExpMatchSlotsSlice
import ObjectArrayWrite

/-! In-range data writes by verifyProperty agree with the exotic array
index update. The writable bit of length is immaterial to this result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchSlots
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open Arrays (lengthOf writeElement)

def Cycle (o : Object) (n : Nat) (w : Bool) (k : Key) (old v : Objects.Value) :=
  let changed := o.put k (.fresh v)
  let restored := changed.put k (.fresh old)
  writeElement o n w k v = (true,changed) ∧ lengthOf changed = some (n,w) ∧
  writeElement changed n w k old = (true,restored) ∧ lengthOf restored = some (n,w) ∧
  lengthOf (restored.erase k) = some (n,w)

theorem cycle_length {o : Object} {k : Key} (size : lengthOf o = some (n,w))
    (index : k.arrayIndex = some j) (small : j < n) (own : o.own k = some (.fresh old))
    (v : Objects.Value) : Cycle o n w k old v := by
  have ne := Arrays.index_ne_length index
  have inside : Arrays.eligible n k = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨_,hit,large⟩ := Arrays.eligible_iff.mp bad
    rw [index] at hit
    cases hit
    exact Nat.not_le_of_gt small large
  let changed := o.put k (.fresh v)
  let restored := changed.put k (.fresh old)
  have put : writeElement o n w k v = (true,changed) := by
    apply Arrays.write_existing w inside
    rw [Object.replacement,own];rfl
  have again : writeElement changed n w k old = (true,restored) := by
    apply Arrays.write_existing w inside
    unfold changed
    rw [Object.replacement,Object.own_put];rfl
  have after := Arrays.write_length ne size put
  rw [inside,ite_eq_right Bool.false_ne_true] at after
  have ready := Arrays.write_length ne after again
  rw [inside,ite_eq_right Bool.false_ne_true] at ready
  refine ⟨put,after,again,ready,?_⟩
  rw [lengthOf,Object.own_erase_other _ (Ne.symm ne)]
  exact ready


end JsProof.Test262.RegExpMatchSlots
