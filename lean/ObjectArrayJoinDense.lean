import ObjectArrayJoinAligned
import ObjectArrayCreate

/-!
The temporary result of an ordinary map has dense own data properties.
Here the array and its receiver are local to the join. Project only
its known data descriptors and leave the separator conversion heap
untouched. There is no fallback for an absent or accessor property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayJoin.Dense
open Values

variable {S α : Type}

def array (embed : α → Value) (xs : List α) :=
  Arrays.build none xs.length (xs.map fun x => some (embed x))

def fetch (o : Object) (owner : ObjectId) (h : Heap S) (i : ObjectId)
    (k : Key) : Option (Outcome S Value) := do
  guard (owner = i)
  let .data x _ _ _ ← o.own k | none
  return (.normal x,h)

def base (o : Object) (owner : ObjectId) : ArraySearch.Ops S where
  get := fetch o owner
  has _ _ _ := none
  box _ _ := none
  convert h v := match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

variable {xs : List α} {x : α} {i : Nat} {v : Value} {s : Text} {h t : Heap S}

theorem slot (embed : α → Value) (hit : item xs i = some x) :
    i < xs.length ∧ Arrays.slot (xs.map fun y => some (embed y)) i = some (embed x) := by
  induction xs generalizing i with
  | nil => cases hit
  | cons a xs ih =>
    cases i with
    | zero => cases hit;exact ⟨Nat.succ_pos _,rfl⟩
    | succ j =>
      obtain ⟨small,visible⟩ := ih (i:=j) hit
      exact ⟨Nat.succ_lt_succ small,visible⟩

theorem property (embed : α → Value) (count : xs.length ≤ Arrays.maxLength)
    (hit : item xs i = some x) :
    (array embed xs).own (Assign.indexKey i) = some (.fresh (embed x)) := by
  obtain ⟨small,visible⟩ := slot embed hit
  have size : (xs.map fun y => some (embed y)).length ≤ Arrays.maxLength := by
    rw [List.length_map];exact count
  rw [array,Arrays.build_slot _ _ size (Nat.lt_of_lt_of_le small count),visible]
  rfl

theorem indexed (embed : α → Value) (count : xs.length ≤ Arrays.maxLength)
    (hit : item xs i = some x) (id : ObjectId) (h : Heap S) :
    (base (array embed xs) id).get h id (Assign.indexKey i) = some (.normal (embed x),h) := by
  change fetch _ _ _ _ _ = _
  rw [fetch,property embed count hit]
  rw [guard,ite_eq_left rfl];rfl

theorem prepared (embed : α → Value) (count : xs.length ≤ Arrays.maxLength)
    (id : ObjectId) (text : Heap S → Value → Option (Outcome S Text))
    (done : delimiter ⟨base (array embed xs) id,text⟩ h v = some (.normal s,t)) :
    prepare ⟨base (array embed xs) id,text⟩ h (.object id) v =
      some (.normal ⟨id,xs.length,s⟩,t) := by
  let ops : Ops S := ⟨base (array embed xs) id,text⟩
  have got : ops.base.get h id Assign.lengthKey =
      some (.normal (.primitive (.number (.ofNat xs.length))),h) := by
    change fetch _ _ _ _ _ = _
    rw [fetch]
    have own : (array embed xs).own Assign.lengthKey = some (Arrays.lengthDesc xs.length true) := rfl
    rw [own]
    rw [guard,ite_eq_left rfl];rfl
  have measured : measure ops h id = some (.normal xs.length,h) := by
    rw [length_read got]
    change some (Completion.normal (ArraySearch.toLength (ArraySearch.truncate (.ofNat xs.length))),h) = _
    rw [ArraySearch.length_nat (Nat.le_trans count (by decide))]
  rw [before_separator (receiver:=.object id) (i:=id) rfl measured,done]
  rfl

end JsProof.Objects.ArrayJoin.Dense
