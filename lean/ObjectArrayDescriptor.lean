import ObjectDefineOwn
import ObjectArrayDefine

/-! ECMA-262 (2025) §§10.4.2.1 and 10.4.2.4. Ordinary validation
precedes any element deletion. A shrink uses a temporarily writable
length and applies the requested lock even when a deletion is blocked.
Number conversion is supplied by the caller. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Arrays
open Values Properties Assign

def element (o : Object) (n : Nat) (w : Bool) (k : Key) (d : Fields) : Option Object :=
  (validate o.extensible (o.own k) d).bind (defineSlot o n w k)

def Element (o : Object) (n : Nat) (w : Bool) (k : Key) (d : Fields) (t : Object) : Prop :=
  ∃ next, Allowed o.extensible (o.own k) d next ∧
    ((eligible n k = false ∧ t = o.put k next) ∨
      ∃ i, k.arrayIndex = some i ∧ n ≤ i ∧ w = true ∧
        t = withLength (o.put k next) (i+1) true)

variable {o t : Object} {d : Fields} {k : Key} {n old : Nat} {w : Bool}

theorem element_iff : element o n w k d = some t ↔ Element o n w k d t := by
  unfold element Element
  constructor
  · intro ok
    obtain ⟨next,allowed,placed⟩ := Assign.bind_some_iff.mp ok
    exact ⟨next,validate_iff.mp allowed,define_slot_iff.mp placed⟩
  · rintro ⟨next,allowed,placed⟩
    exact Assign.bind_some_iff.mpr ⟨next,validate_iff.mpr allowed,define_slot_iff.mpr placed⟩

theorem element_locked (high : eligible n k = true) : element o n false k d = none := by
  cases found : element o n false k d with
  | none => rfl
  | some after =>
    obtain ⟨_,_,ok⟩ := element_iff.mp found
    rcases ok with ⟨no,_⟩ | ⟨_,_,_,no,_⟩
    · cases no.symm.trans high
    · cases no

def ordinary (o : Object) (d : Fields) : Bool × Object :=
  match define o lengthKey d with
  | none => (false,o)
  | some t => (true,t)

def lengthFields (d : Fields) (n : Nat) : Fields :=
  { d with value := some (.primitive (.number (.ofNat n))) }

def provisional (d : Fields) (n : Nat) : Fields :=
  { lengthFields d n with writable := some true }

def lockLength (o : Object) : Object :=
  match o.own lengthKey with
  | some (.data x _ e c) => o.put lengthKey (.data x false e c)
  | _ => o

def closeLength (d : Fields) (o : Object) : Object :=
  if d.writable.getD true then o else lockLength o

def changeSize (o : Object) (old : Nat) (w : Bool) (d : Fields) (n : Nat) : Bool × Object :=
  if old ≤ n then ordinary o (lengthFields d n)
  else if !w then (false,o)
  else if (define o lengthKey (provisional d n)).isSome then
    let result := resize o old n
    (result.1,closeLength d result.2)
  else (false,o)

-- Failure of Number-to-length conversion is a RangeError, a different
-- outcome from rejection by [[DefineOwnProperty]].
def fromNumber (o : Object) (old : Nat) (w : Bool) (d : Fields) (x : Number) :
    Option (Bool × Object) :=
  (asLength x).map (changeSize o old w d)

theorem range_iff (x : Number) : fromNumber o old w d x = none ↔
    ¬ ∃ n, n ≤ maxLength ∧ ∃ sign, x.finiteUnits = some (sign,n*2^1074) ∧
      (sign = false ∨ n = 0) := by
  unfold fromNumber
  constructor
  · rintro bad ⟨n,admitted⟩
    rw [(asLength_iff x n).mpr admitted] at bad
    cases bad
  · intro impossible
    cases e : asLength x with
    | none => rfl
    | some n => exact False.elim (impossible ⟨n,(asLength_iff x n).mp e⟩)

theorem grow_iff (large : old ≤ n) : changeSize o old w d n = (true,t) ↔
    Applied o lengthKey (lengthFields d n) t := by
  rw [changeSize,ite_eq_left large,ordinary,← define_iff]
  cases define o lengthKey (lengthFields d n) <;> simp

theorem locked_shrink (less : n < old) :
    changeSize o old false d n = (false,o) := by
  rw [changeSize,ite_eq_right (Nat.not_le_of_gt less)]
  rfl

theorem incompatible_shrink (less : n < old)
    (bad : ¬ ∃ t, Applied o lengthKey (provisional d n) t) :
    changeSize o old true d n = (false,o) := by
  rw [changeSize,ite_eq_right (Nat.not_le_of_gt less),rejected_iff.mpr bad]
  rfl

theorem shrink (less : n < old) (ok : Applied o lengthKey (provisional d n) t) :
    changeSize o old true d n = ((resize o old n).1,closeLength d (resize o old n).2) := by
  rw [changeSize,ite_eq_right (Nat.not_le_of_gt less),define_iff.mpr ok]
  rfl

theorem lock_frame (o : Object) (other : k ≠ lengthKey) :
    (lockLength o).own k = o.own k := by
  rw [lockLength]
  split
  · exact Object.own_put_other _ other _
  · rfl

theorem locked_size (known : lengthOf o = some (n,w)) :
    lengthOf (lockLength o) = some (n,false) := by
  rw [lengthOf] at known
  cases hit : o.own lengthKey with
  | none => rw [hit] at known; cases known
  | some desc =>
    rw [hit] at known
    cases desc with
    | accessor => cases known
    | data v a e c =>
      cases v with
      | primitive value =>
        cases value with
        | number x =>
          cases e <;> cases c <;> try cases known
          rw [lockLength,hit,lengthOf,Object.own_put]
          change (asLength x).map (fun m => (m,false)) = some (n,false)
          change (asLength x).map (fun m => (m,a)) = some (n,w) at known
          cases found : asLength x with
          | none => rw [found] at known; cases known
          | some m => rw [found] at known; cases known; rfl
        | _ => cases known
      | _ => cases known

theorem closed_size (d : Fields) (known : lengthOf o = some (n,true)) :
    lengthOf (closeLength d o) = some (n,d.writable.getD true) := by
  rw [closeLength]
  cases d.writable.getD true
  · exact locked_size known
  · exact known

theorem shrink_done (less : n < old) (small : n ≤ maxLength)
    (ok : Applied o lengthKey (provisional d n) t)
    (success : changeSize o old true d n = (true,after)) :
    after = closeLength d (eraseAll (withLength o n true) (deletions o n)) ∧
      lengthOf after = some (n,d.writable.getD true) := by
  rw [shrink less ok] at success
  cases e : resize o old n with
  | mk accepted result =>
    rw [e] at success
    cases success
    exact ⟨congrArg _ (resize_shrink less e),closed_size d (resize_length small e)⟩

theorem shrink_blocked (less : n < old) (ok : Applied o lengthKey (provisional d n) t)
    (failure : changeSize o old true d n = (false,after)) :
    ∃ front q back desc i, deletions o n = front ++ q :: back ∧
      q.arrayIndex = some i ∧ n ≤ i ∧
      (eraseAll (withLength o n true) front).own q = some desc ∧ desc.configurable = false ∧
      after = closeLength d (withLength (eraseAll (withLength o n true) front) (i+1) true) ∧
      lengthOf after = some (i+1,d.writable.getD true) := by
  rw [shrink less ok] at failure
  cases e : resize o old n with
  | mk accepted result =>
    rw [e] at failure
    cases failure
    obtain ⟨_,front,q,back,desc,i,order,index,low,hit,blocked,last,size⟩ := resize_blocked e
    exact ⟨front,q,back,desc,i,order,index,low,hit,blocked,congrArg _ last,closed_size d size⟩

end JsProof.Objects.Arrays
