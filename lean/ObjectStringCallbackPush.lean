import ObjectArrayWrite
import ObjectArrayEnds
import ObjectArrayCreate

/-! A single-item push on the callback log. The array is fresh,
dense, extensible and its prototype has no inherited numeric setter.
Observe the current own length and a vacant slot, perform the indexed
write and then the final length assignment in the push plan. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.CallbackLog
open Assign (lengthKey indexKey)
open Arrays (lengthDesc maxLength)

def push (o : Object) (n : Nat) (v : Value) : Option Object := do
  if n < maxLength ∧ o.own lengthKey = some (lengthDesc n true) ∧
      o.own (indexKey n) = none ∧ o.extensible = true then
    let (ok,t) := Arrays.writeElement o n true (indexKey n) v
    if ok then return Arrays.withLength t (n+1) true else none
  else none

structure Pushed (o : Object) (n : Nat) (v : Value) (result : Object) : Prop where
  steps : ∀ i, (ArrayEnds.insert i n n [v]).script =
    [.put i n v,.resize i (n+1)]
  safe : n < maxLength
  old : Arrays.lengthOf o = some (n,true)
  vacant : o.own (indexKey n) = none
  write : ∃ t, Arrays.writeElement o n true (indexKey n) v = (true,t) ∧
    Arrays.lengthOf t = some (n+1,true) ∧ result = Arrays.withLength t (n+1) true
  newSize : Arrays.lengthOf result = some (n+1,true)
  newest : result.own (indexKey n) = some (.fresh v)
  frame : ∀ k, k ≠ indexKey n → k ≠ lengthKey → result.own k = o.own k

theorem pushed (ok : push o n v = some result) : Pushed o n v result := by
  rw [push] at ok
  split at ok
  next permitted =>
    obtain ⟨small,size,vacant,extensible⟩ := permitted
    have defn : o.replacement (indexKey n) v = some (.fresh v) := by
      rw [Object.replacement,vacant,extensible]
      rfl
    have valid := Arrays.indexKey_parses small
    have write := Arrays.write_extend valid (Nat.le_refl n) defn
    rw [write] at ok
    cases ok
    refine ⟨fun i => ArrayEnds.push i n [v],small,?_,vacant,
      ⟨_,write,Arrays.length_read _ true small,rfl⟩,
      Arrays.length_read _ true small,?_,?_⟩
    · rw [Arrays.lengthOf,size,Arrays.lengthDesc]
      dsimp only
      rw [Arrays.asLength_natural (Nat.le_of_lt small)]
      rfl
    · rw [Arrays.length_frame _ _ _ (Arrays.index_ne_length valid),
        Arrays.write_readback write,defn]
    · intro k ne other
      rw [Arrays.length_frame _ _ _ other]
      exact Arrays.write_frame ne other write
  next => cases ok

end JsProof.Objects.Strings.CallbackLog
