import ObjectArraySetLength

/-!
Causal order and preservation lemmas. A conversion can lock
length. The decision must use the length descriptor that the second
conversion leaves on the array. An escaping error carries exactly the heap
where the relevant operation terminated.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arrays.SetLength
open Values

set_option exponentiation.threshold 4096
open Assign (lengthKey)
open Properties (Fields)
open RegExpSplit (uint)

variable {S : Type} {ops : Code S} {proto i n : Nat} {d : Fields} {v err : Value}
  {h t u z : Heap S} {first second : Number} {result : Bool} {o : Object}

theorem restore (node : h.node i = some o) : h.setNode i o = h := by
  obtain ⟨xs,extra⟩ := h
  suffices xs.set i o = xs by rw [Heap.setNode,this]
  induction xs generalizing i with
  | nil => cases i <;> cases node
  | cons x xs ih =>
    cases i with
    | zero => cases node;rfl
    | succ i =>
      change x::(xs.set i o) = x::xs
      rw [ih (i:=i) node]

theorem no_value (absent : d.value = none) (node : h.node i = some o) :
    Applied ops proto i d h (store h i (ordinary o d)) := by
  rw [Applied,absent]
  exact ⟨o,node,rfl⟩

theorem first_abrupt (value : d.value = some v) (bad : Converted ops v h (.throwValue err,t)) :
    Applied ops proto i d h (.throwValue err,t) := by
  rw [Applied,value]
  exact .thrown bad

theorem second_abrupt (value : d.value = some v) (got : Converted ops v h (.normal first,t))
    (bad : Converted ops v t (.throwValue err,u)) :
    Applied ops proto i d h (.throwValue err,u) := by
  rw [Applied,value]
  exact .normal got (.thrown bad)

theorem before_validation (value : d.value = some v)
    (got : Converted ops v h (.normal first,t)) (again : Converted ops v t (.normal second,u))
    (diff : compare first second = false) : Applied ops proto i d h (range proto u) := by
  rw [Applied,value]
  exact .normal got (.normal again (.rangeError diff))

theorem normal_iff (value : d.value = some v) :
    Applied ops proto i d h (.normal result,z) ↔
      ∃ first t second u o n w newObj, Converted ops v h (.normal first,t) ∧
        Converted ops v t (.normal second,u) ∧ compare first second = true ∧
        u.node i = some o ∧ lengthOf o = some (n,w) ∧
        changeSize o n w d (uint first) = (result,newObj) ∧ z = u.setNode i newObj := by
  rw [Applied,value]
  constructor
  · intro proof
    cases proof with
    | @normal first t _ got next =>
      cases next with
      | @normal second u _ again commit =>
        generalize pair : (Completion.normal result,z) = out at commit
        cases commit with
        | rangeError => cases pair
        | @resized o n w checked node size =>
          cases pair
          exact ⟨first,t,second,u,o,n,w,_,got,again,checked,node,size,rfl,rfl⟩
  · rintro ⟨x,t,y,u,o,n,w,newObj,got,again,checked,node,size,change,rfl⟩
    have commit := Commits.resized (proto:=proto) (d:=d) checked node size
    rw [change] at commit
    exact .normal got (.normal again commit)

theorem locked_by_conversion (value : d.value = some v)
    (got : Converted ops v h (.normal first,t)) (again : Converted ops v t (.normal second,u))
    (same : compare first second = true) (node : u.node i = some o)
    (locked : lengthOf o = some (n,false)) (smaller : uint first < n) :
    Applied ops proto i d h (.normal false,u) :=
  (normal_iff value).mpr ⟨first,t,second,u,o,n,false,o,got,again,same,node,locked,
    locked_shrink smaller,(restore node).symm⟩

def requested (v : Value) : Fields := {value:=some v,writable:=some true}

theorem no_unlock (locked : o.own lengthKey = some (lengthDesc n false))
    (k : Nat) (v : Value) :
    changeSize o n false (requested v) k = (false,o) := by
  by_cases larger : n ≤ k
  · rw [changeSize,ite_eq_left larger,ordinary,Properties.define,locked]
    rfl
  · exact locked_shrink (Nat.lt_of_not_ge larger)

theorem reenable_rejected (got : Converted ops v h (.normal first,t))
    (again : Converted ops v t (.normal second,u)) (same : compare first second = true)
    (node : u.node i = some o) (locked : o.own lengthKey = some (lengthDesc n false))
    (small : n ≤ maxLength) :
    Applied ops proto i (requested v) h (.normal false,u) := by
  have size : lengthOf o = some (n,false) := by
    rw [lengthOf,locked,lengthDesc]
    change (asLength (.ofNat n)).map (fun m => (m,false)) = _
    rw [asLength_natural small];rfl
  exact (normal_iff (v:=v) rfl).mpr ⟨first,t,second,u,o,n,false,o,got,again,same,
    node,size,no_unlock locked _ _,(restore node).symm⟩

theorem same_small (small : n ≤ maxLength) : compare (.ofNat n) (.ofNat n) = true := by
  rw [compare,RegExpSplit.small_uint small,Number.sameValueZero_iff];exact .inl rfl

theorem zero :
    uint .negZero = 0 ∧ compare .negZero .posZero = true ∧
    compare .posZero .negZero = true ∧ compare .nan .nan = false :=
  ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Objects.Arrays.SetLength
