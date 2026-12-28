import ObjectIteratorDemand
import ObjectArrayDefine
import ObjectArrayCreate

/-!
An iterable Array.from loop under the intrinsic Array constructor and
no mapper, ECMA-262 2025 §23.1.2.1. The result object is allocated by
the caller before opening the iterator. Each yielded item is defined
as a fresh own data property before the next step. Defer if the result
is not a fresh array of the expected shape or any step is abrupt.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Collect
open Assignment.Closing (Hooks)
open Assign (indexKey lengthKey)

variable {S : Type}

def available (o : Object) (n : Nat) : Bool :=
  decide (Arrays.lengthOf o = some (n,true)) && o.extensible

def put (h : Heap S) (id : ObjectId) (n : Nat) (v : Value) : Option (Heap S) := do
  let old ← h.node id
  guard (available old n && (old.own (indexKey n)).isNone && decide (n < Arrays.maxLength))
  let obj ← Arrays.defineSlot old n true (indexKey n) (.fresh v)
  return h.setNode id obj

def finish (h : Heap S) (id : ObjectId) (n : Nat) : Option (Heap S) := do
  let obj ← h.node id
  guard (available obj n)
  return h.setNode id (Arrays.withLength obj n true)

theorem written {h t : Heap S} {id n v} (ok : put h id n v = some t) :
    ∃ obj, t.node id = some obj ∧ obj.own (indexKey n) = some (.fresh v) ∧
      Arrays.lengthOf obj = some (n+1,true) ∧ t.extra = h.extra := by
  obtain ⟨o,found,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨obj,made,eq⟩ := Assign.bind_some_iff.mp rest
  have valid : (available o n && (o.own (indexKey n)).isNone &&
      decide (n < Arrays.maxLength)) = true := by
    unfold guard at hit
    split at hit
    next yes => exact yes
    · cases hit
  obtain ⟨checked,small⟩ := Bool.and_eq_true_iff.mp valid
  have len : Arrays.lengthOf o = some (n,true) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have idx := Arrays.indexKey_parses (of_decide_eq_true small)
  have result := Arrays.defined_length made idx len
  rw [Nat.max_eq_right (Nat.le_succ _)] at result
  cases eq
  exact ⟨obj,Heap.node_setNode found _,Arrays.defined_slot made,result,rfl⟩

def fill (ops : Hooks S) (r : Record) (id : ObjectId) :
    Nat → Heap S → Nat → Option (Heap S)
  | 0,_,_ => none
  | n+1,h,k => do
    guard (decide (k < 9007199254740991))
    let (move,t) ← step ops true r h
    match move with
    | .failed .. => none
    | .exhausted => finish t id k
    | .item v => fill ops r id n (← put t id k v) (k+1)

inductive Fills (ops : Hooks S) (r : Record) (id : ObjectId) :
    Heap S → Nat → Nat → Heap S → Prop where
  | done (safe : k < 9007199254740991) (reached : Moved ops true r h (.exhausted,t))
      (final : finish t id k = some z) : Fills ops r id h k 1 z
  | item (safe : k < 9007199254740991) (reached : Moved ops true r h (.item v,t))
      (wrote : put t id k v = some u) (more : Fills ops r id u (k+1) n z) :
      Fills ops r id h k (n+1) z

variable {ops : Hooks S} {r : Record} {id k n budget : Nat} {h z : Heap S}

theorem Fills.run (ok : Fills ops r id h k n z) (enough : n ≤ budget) :
    fill ops r id budget h k = some z := by
  induction ok generalizing budget with
  | done safe reached final =>
    cases budget with
    | zero => cases enough
    | succ =>
      rw [fill,decide_eq_true safe,reached.run]
      exact final
  | item safe reached wrote _ ih =>
    cases budget with
    | zero => cases enough
    | succ =>
      rw [fill,decide_eq_true safe,reached.run]
      dsimp only [guard, bind, pure, Option.bind]
      rw [wrote]
      exact ih (Nat.le_of_succ_le_succ enough)

theorem fill_iff :
    fill ops r id budget h k = some z ↔ ∃ n, n ≤ budget ∧ Fills ops r id h k n z := by
  constructor
  · intro ok
    induction budget generalizing h k with
    | zero => cases ok
    | succ n ih =>
      obtain ⟨_,possible,rest⟩ := Assign.bind_some_iff.mp ok
      have safe : k < 9007199254740991 := by
        unfold guard at possible
        split at possible
        next yes => exact of_decide_eq_true yes
        · cases possible
      obtain ⟨⟨event,t⟩,got,rest⟩ := Assign.bind_some_iff.mp rest
      cases event with
      | failed => cases rest
      | exhausted =>
        exact ⟨1,Nat.succ_le_succ (Nat.zero_le _),.done safe (step_iff.mp got) rest⟩
      | item v =>
        obtain ⟨u,made,next⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨count,le,reached⟩ := ih next
        exact ⟨count+1,Nat.succ_le_succ le,.item safe (step_iff.mp got) made reached⟩
  · rintro ⟨_,le,got⟩
    exact got.run le

theorem Fills.unique {m t} (one : Fills ops r id h k n z) (two : Fills ops r id h k m t) :
    z = t :=
  Option.some.inj ((one.run (Nat.le_max_left n m)).symm.trans (two.run (Nat.le_max_right n m)))

end Collect

end JsProof.Objects.Iteration
