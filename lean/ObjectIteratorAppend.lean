import ObjectArrayEnds
import ObjectIteratorCollect

/-!
Array.prototype.push as used by callbacks on fresh, dense, mutable
arrays with a pristine prototype. A slot beyond the current end has
no inherited setter on these receivers. Its successful Set therefore
agrees with defining a fresh data property. Preserve the separate final
length write, as in the ArrayEnds edit plan.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Append
open Assign (indexKey)
open Arrays (writeElement lengthOf maxLength)

variable {S : Type}

/-- The caller excludes indexed setters on the array prototype. -/
theorem fresh_set {o after : Object} {n : Nat} {v : Value}
    (small : n < maxLength) (absent : o.own (indexKey n) = none) (ok : o.extensible = true)
    (write : Arrays.defineSlot o n true (indexKey n) (.fresh v) = some after) :
    writeElement o n true (indexKey n) v = (true,after) := by
  have idx := Arrays.indexKey_parses small
  have yes : o.replacement (indexKey n) v = some (.fresh v) := by
    rw [Object.replacement,absent,ok];rfl
  rw [Arrays.write_extend idx (Nat.le_refl n) yes]
  rw [Arrays.defineSlot,Arrays.eligible_iff.mpr ⟨n,idx,Nat.le_refl n⟩,idx] at write
  cases write
  rfl

inductive Executes : Heap S → List ArrayEdit.Action → Heap S → Prop where
  | done (last : Collect.finish h i n = some t) : Executes h [.resize i n] t
  | item (write : Collect.put h i n v = some t) (rest : Executes t script z) :
      Executes h (.put i n v :: script) z

def go (i : ObjectId) : Heap S → Nat → List Value → Option (Heap S)
  | h,n,[] => Collect.finish h i n
  | h,n,v::vs => do go i (← Collect.put h i n v) (n+1) vs

theorem go_iff {i h n xs} {z : Heap S} :
    go i h n xs = some z ↔
    Executes h (ArrayEdit.placements i n xs ++ [.resize i (n+xs.length)]) z := by
  induction xs generalizing h n with
  | nil =>
    constructor
    · exact fun ok => .done ok
    · intro ok;cases ok with | done last => exact last
  | cons v xs ih =>
    have eq : n + (v::xs).length = n+1+xs.length := by
      rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm n xs.length 1]
    rw [go,ArrayEdit.placements,List.cons_append,eq]
    constructor
    · intro ok
      obtain ⟨t,write,rest⟩ := Assign.bind_some_iff.mp ok
      exact .item write (ih.mp rest)
    · intro ok
      cases ok with
      | item write rest => exact Assign.bind_some_iff.mpr ⟨_,write,ih.mpr rest⟩

def push (h : Heap S) (i : ObjectId) (xs : List Value) : Option (Heap S) := do
  let o ← h.node i
  let (n,.true) ← lengthOf o | none
  guard (decide (n + xs.length ≤ maxLength))
  go i h n xs

theorem plan {h z : Heap S} {i xs} (ok : push h i xs = some z) :
    ∃ o n, h.node i = some o ∧ lengthOf o = some (n,true) ∧ n+xs.length ≤ maxLength ∧
      Executes h (ArrayEnds.insert i n n xs).script z := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨n,w⟩,size,rest⟩ := Assign.bind_some_iff.mp rest
  cases w with
  | false => cases rest
  | true =>
    obtain ⟨_,hit,ran⟩ := Assign.bind_some_iff.mp rest
    have small : n+xs.length ≤ maxLength := by
      unfold guard at hit
      split at hit
      next yes => exact of_decide_eq_true yes
      · cases hit
    refine ⟨o,n,node,size,small,?_⟩
    rw [ArrayEnds.push]
    exact go_iff.mp ran

end Append

end JsProof.Objects.Iteration
