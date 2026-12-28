import ObjectRegExpNestMatch
import ObjectStringCallbackPush

/-! A dense expected array can be initialized with a singleton or
filled by successive one-element pushes. Keep every indexed entry
and prove that all remaining array indices are absent. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpNest
open Values (Text)
open Assign (lengthKey indexKey)
open Arrays (maxLength lengthDesc build)
open Strings.CallbackLog (Pushed push pushed)

def value (s : Text) := Value.primitive (.text s)
def empty := build (some 1) 0 []
def single (s : Text) := build (some 1) 1 [some (value s)]

structure Dense (s : Text) (n : Nat) (o : Object) : Prop where
  proto : o.prototype = some 1
  openObject : o.extensible = true
  length : o.own lengthKey = some (lengthDesc n true)
  item : ∀ i, i < n → o.own (indexKey i) = some (.fresh (value s))
  vacant : ∀ i, n ≤ i → i < maxLength → o.own (indexKey i) = none
  free : ∀ k : Key, k.arrayIndex = none → k ≠ lengthKey → o.own k = none

theorem empty_dense (s : Text) : Dense s 0 empty := by
  refine ⟨rfl,rfl,rfl,fun _ small => (False.elim (Nat.not_lt_zero _ small)),?_,?_⟩
  · intro i _ lt
    exact Arrays.build_slot _ _ (by decide : ([] : Arrays.Slots).length ≤ maxLength) lt
  · intro k _ ne
    change (if k = lengthKey then _ else none) = _
    exact ite_eq_right ne

theorem single_dense (s : Text) : Dense s 1 (single s) := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
  · intro i lt
    cases i with
    | zero => rfl
    | succ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ lt))
  · intro i le lt
    have size : [some (value s)].length ≤ maxLength := by change 1 ≤ maxLength;decide
    rw [single,Arrays.build_slot _ _ size lt]
    cases i with
    | zero => cases le
    | succ => rfl
  · intro k name ne
    change (if k = lengthKey then _ else if k = indexKey 0 then _ else none) = _
    rw [ite_eq_right ne,ite_eq_right (Ne.symm (RegExpCore.disjoint
      (show 0 < maxLength by decide) name))]

def add (o : Object) (n : Nat) (s : Text) :=
  let indexed := o.put (indexKey n) (.fresh (value s))
  Arrays.withLength (Arrays.withLength indexed (n+1) true) (n+1) true

theorem Dense.append (old : Dense s n o) (small : n < maxLength) :
    Pushed o n (value s) (add o n s) ∧ Dense s (n+1) (add o n s) := by
  have vacant := old.vacant n (Nat.le_refl n) small
  have permit : o.replacement (indexKey n) (value s) = some (.fresh (value s)) := by
    rw [Object.replacement,vacant,old.openObject]
    rfl
  have hit : push o n (value s) = some (add o n s) := by
    rw [push,ite_eq_left (And.intro small ⟨old.length,vacant,old.openObject⟩),
      Arrays.write_extend (Arrays.indexKey_parses small) (Nat.le_refl n) permit]
    rfl
  have step := pushed hit
  refine ⟨step,old.proto,old.openObject,Object.own_put ..,?_,?_,?_⟩
  · intro i lt
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with
    | inl eq => subst i;exact step.newest
    | inr lower =>
      have size := Nat.lt_trans lower small
      have ne : indexKey i ≠ indexKey n :=
        fun eq => Nat.ne_of_lt lower (Arrays.indexKey_injective size small eq)
      rw [step.frame _ ne (Arrays.indexKey_not_length size),old.item i lower]
  · intro i lower size
    have ne : indexKey i ≠ indexKey n :=
      fun eq => Nat.ne_of_gt lower (Arrays.indexKey_injective size small eq)
    rw [step.frame _ ne (Arrays.indexKey_not_length size)]
    exact old.vacant i (Nat.le_of_succ_le lower) size
  · intro k name ne
    rw [step.frame _ (Ne.symm (RegExpCore.disjoint small name)) ne,old.free _ name ne]

end JsProof.Objects.RegExpNest
