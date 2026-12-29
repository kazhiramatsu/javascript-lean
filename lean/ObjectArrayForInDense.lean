import ObjectArrayWrite
import ObjectArrayCreate

/-! Consecutive assignments on a fresh array. Keep the non-enumerable
length property, dense initialized indices, and an arbitrary invariant
for their values. The receiver projects away a pristine prototype chain
with no indexed properties and no inherited enumerable names. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Arrays.DenseForIn
open Assign (indexKey lengthKey)

def empty := build none 0 []

def extend (o : Object) (n : Nat) (v : Value) :=
  withLength (o.put (indexKey n) (.fresh v)) (n+1) true

structure Dense (P : Value → Prop) (o : Object) (n : Nat) : Prop where
  size : lengthOf o = some (n,true)
  usable : o.extensible = true
  top : o.prototype = none
  holes : ∀ i, n ≤ i → i < maxLength → o.own (indexKey i) = none
  filled : ∀ i, i < n → ∃ v, o.own (indexKey i) = some (.fresh v)
  safe : ∀ key d, o.own key = some d → d.enumerable = true → ∃ i v, i < n ∧ key = indexKey i ∧ d = .fresh v ∧ P v

theorem fresh (P : Value → Prop) : Dense P empty 0 := by
  refine ⟨build_length _ _ (Nat.zero_le _),rfl,rfl,?_,?_,?_⟩
  · intro i _ small
    change (if indexKey i = lengthKey then some (lengthDesc 0 true) else none) = none
    exact ite_eq_right (indexKey_not_length small)
  · intro i small; cases small
  · intro k d found shown
    change (if k = lengthKey then some (lengthDesc 0 true) else none) = some d at found
    by_cases same : k = lengthKey
    · rw [ite_eq_left same] at found; cases found; cases shown
    · rw [ite_eq_right same] at found; cases found

section
variable {P : Value → Prop} {o : Object} {v : Value} {n i : Nat}

theorem Dense.write (ready : Dense P o n) (small : n < maxLength) (v : Value) :
    writeElement o n true (indexKey n) v = (true,extend o n v) := by
  have added : o.replacement (indexKey n) v = some (.fresh v) := by
    rw [Object.replacement,ready.holes _ (Nat.le_refl _) small,ready.usable]
    rfl
  exact write_extend (indexKey_parses small) (Nat.le_refl _) added

theorem extend_old (small : n < maxLength) (other : i < maxLength) (diff : i ≠ n) :
    (extend o n v).own (indexKey i) = o.own (indexKey i) := by
  have apart : indexKey i ≠ indexKey n := fun eq => diff (indexKey_injective other small eq)
  rw [extend,length_frame _ _ _ (indexKey_not_length other),Object.own_put_other _ apart]

theorem Dense.extend_one (ready : Dense P o n) (small : n < maxLength) (good : P v) :
    Dense P (extend o n v) (n+1) := by
  refine ⟨length_read _ _ small,ready.usable,ready.top,?_,?_,?_⟩
  · intro i past fits
    rw [extend_old small fits (Nat.ne_of_gt past)]
    exact ready.holes _ (Nat.le_of_lt past) fits
  · intro i wrote
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ wrote) with before|rfl
    · rw [extend_old small (Nat.lt_trans before small) (Nat.ne_of_lt before)]
      exact ready.filled _ before
    · exact ⟨v,by rw [extend,length_frame _ _ _ (indexKey_not_length small),Object.own_put]⟩
  · intro k d own shown
    by_cases length : k = lengthKey
    · rw [length,extend,withLength,Object.own_put] at own
      cases own; cases shown
    rw [extend,length_frame _ _ _ length] at own
    by_cases current : k = indexKey n
    · rw [current,Object.own_put] at own
      cases own
      exact ⟨n,v,Nat.lt_succ_self _,current,rfl,good⟩
    rw [Object.own_put_other _ current] at own
    obtain ⟨i,x,old,idx,cell,safe⟩ := ready.safe k d own shown
    exact ⟨i,x,Nat.lt_succ_of_lt old,idx,cell,safe⟩

end

inductive Writes : Nat → Object → List Value → Object → Prop where
  | done : Writes n o [] o
  | more (size : lengthOf o = some (n,true))
      (write : writeElement o n true (indexKey n) v = (true,next))
      (tail : Writes (n+1) next vs out) : Writes n o (v::vs) out

theorem writes {P : Value → Prop} {o : Object} {n : Nat} {xs : List Value} (ready : Dense P o n) (small : n + xs.length ≤ maxLength)
    (good : ∀ v ∈ xs, P v) : ∃ out, Writes n o xs out ∧ Dense P out (n + xs.length) := by
  induction xs generalizing n o with
  | nil => exact ⟨o,.done,ready⟩
  | cons v vs ih =>
    rw [List.length_cons,← Nat.add_assoc,Nat.add_right_comm] at small ⊢
    have next := Nat.le_trans (Nat.le_add_right (n+1) vs.length) small
    have filled := ready.extend_one next (good v (.head _))
    obtain ⟨out,written,ok⟩ := ih filled small (fun x mem => good x (.tail _ mem))
    exact ⟨out,.more ready.size (ready.write next v) written,ok⟩

end JsProof.Objects.Arrays.DenseForIn
