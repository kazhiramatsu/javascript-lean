import FlowClassMatchLogPush

/-! The relational push rule reads decoded array length. Its executable counterpart requires the canonical positive zero representation. -/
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

def indexed (o : Object) (n : Nat) (v : Objects.Value) : Option Object :=
  if n < maxLength ∧ lengthOf o = some (n,true) ∧ o.own (indexKey n) = none then
    let (ok,t) := writeElement o n true (indexKey n) v
    if ok then some t else none
  else none

def decoded (o : Object) (n : Nat) (v : Objects.Value) : Option Object :=
  (indexed o n v).map fun t => withLength t (n+1) true

theorem encoded (small : n < maxLength)
    (old : o.own lengthKey = some (lengthDesc n true)) : lengthOf o = some (n,true) := by
  rw [lengthOf,old,Arrays.lengthDesc]
  dsimp only
  rw [Arrays.asLength_natural (Nat.le_of_lt small)]
  rfl

theorem decoded_iff : decoded o n v = some p ↔ Pushed o n v p := by
  constructor
  · intro hit
    obtain ⟨t,row,rfl⟩ := Assign.map_some hit
    rw [indexed] at row
    split at row
    next ok =>
      obtain ⟨small,old,vacant⟩ := ok
      cases write : writeElement o n true (indexKey n) v with
      | mk ok out =>
        rw [write] at row
        cases ok with
        | false => cases row
        | true =>
          cases row
          have idx := Arrays.indexKey_parses small
          have read := Arrays.write_readback write
          obtain ⟨d,change,_⟩ := Arrays.write_changed write
          rw [Object.replacement,vacant] at change
          dsimp only at change
          split at change
          next ext =>
            cases change
            have extended := Arrays.write_length (Arrays.index_ne_length idx) old write
            rw [ite_eq_left (Arrays.eligible_iff.mpr ⟨_,idx,Nat.le_refl _⟩),idx] at extended
            refine ⟨fun i => ArrayEnds.push i n [v],small,old,vacant,⟨_,write,extended,rfl⟩,
              Arrays.length_read _ true small,?_,?_⟩
            · rw [Arrays.length_frame _ _ _ (Arrays.index_ne_length idx),read,
                Object.replacement,vacant]
              exact ite_eq_left ext
            intro k ne other
            rw [Arrays.length_frame _ _ _ other]
            exact Arrays.write_frame ne other write
          next => cases change
    next => cases row
  intro ok
  obtain ⟨t,write,_,rfl⟩ := ok.write
  rw [decoded,indexed,ite_eq_left ⟨ok.safe,ok.old,ok.vacant⟩,write]
  rfl

end JsProof.Flow.CallbackPush
