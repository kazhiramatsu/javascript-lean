import FlowClassCollectorPush

/-! For a canonical writable length, the decoded store and the executable push coincide. A raw negative-zero slot separates the two tests, without asserting reachability from source. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.CallbackPush
open Objects
open Objects.Assign (lengthKey indexKey)
open Objects.Arrays (maxLength lengthDesc lengthOf withLength writeElement)
open Objects.Strings.CallbackLog (Pushed push)
open Linear (Code machine effect fetch)
open Linear.Commands (receipt)
variable {S : Type} {h t : Heap S} {i : ObjectId} {n : Nat} {v : Objects.Value}
  {o p : Object}

theorem canonical (size : o.own lengthKey = some (lengthDesc n true)) :
    push o n v = some p ↔ Pushed o n v p := by
  refine ⟨Strings.CallbackLog.pushed,?_⟩
  intro ok
  obtain ⟨t,write,_,rfl⟩ := ok.write
  have openObj : o.extensible = true := by
    by_cases hit : o.extensible = true
    · exact hit
    have no : o.replacement (indexKey n) v = none := by
      rw [Object.replacement,ok.vacant]
      exact ite_eq_right hit
    rw [Arrays.write_denied _ _ no] at write
    cases write
  rw [push,ite_eq_left ⟨ok.safe,size,ok.vacant,openObj⟩,write]
  rfl

def signedLog : Object :=
  { properties := [(lengthKey,.data (.primitive (.number Values.Number.negZero)) true false false)] }

set_option exponentiation.threshold 2048 in
theorem signed_slot (v : Objects.Value) :
    (∃ p, Pushed signedLog 0 v p) ∧ push signedLog 0 v = none := by
  have valid : (indexKey 0).arrayIndex = some 0 := Arrays.indexKey_parses (by decide)
  have fresh : signedLog.replacement (indexKey 0) v = some (.fresh v) := by rfl
  have write := Arrays.write_extend valid (Nat.le_refl _) fresh
  constructor
  · refine ⟨withLength (withLength (signedLog.put (indexKey 0) (.fresh v)) 1 true) 1 true,
      decoded_iff.mp ?_⟩
    rw [decoded,indexed,ite_eq_left ⟨by decide,by rfl,by rfl⟩,write]
    rfl
  have bad : signedLog.own lengthKey ≠ some (lengthDesc 0 true) := by decide
  rw [push,ite_eq_right (fun eq => bad eq.2.1)]

end JsProof.Flow.CallbackPush
