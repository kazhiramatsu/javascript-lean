import ObjectEnumerateIndexed

/-!
The descriptor list in an indexed literal is the result of defining each
field in turn. Distinct canonical array indices cannot shadow an earlier
entry, even if a prototype supplies a setter.
-/
set_option Elab.async false
namespace JsProof.Objects.Enumerate.Indexed
open Assign (indexKey)
open Arrays (maxLength indexKey_injective)
variable {id : α → Nat} {lo : Nat} {xs : List α} {x : α}

def Earlier (id : α → Nat) (lo : Nat) (xs : List α) :=
  ∀ y ∈ xs, id y < lo

theorem Earlier.step (prev : Earlier id lo xs) (ord : lo ≤ id x) :
    Earlier id (id x+1) (xs ++ [x]) := by
  intro y mem
  rcases List.mem_append.mp mem with before | now
  · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (prev y before)) ord)
  obtain rfl := List.mem_singleton.mp now
  exact Nat.lt_succ_self _

theorem fresh_append (proto : Option ObjectId) (value : α → Value)
    (prev : Earlier id lo xs) (ord : lo ≤ id x) (small : id x < maxLength) :
    (table proto id value xs).own (indexKey (id x)) = none ∧
    (table proto id value xs).put (indexKey (id x)) (.fresh (value x)) =
      table proto id value (xs ++ [x]) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a ys ih =>
    have lt := Nat.lt_of_lt_of_le (prev a (.head _)) ord
    have ne : indexKey (id x) ≠ indexKey (id a) := fun eq =>
      Nat.ne_of_lt lt (indexKey_injective (Nat.lt_trans lt small) small eq.symm)
    obtain ⟨miss,next⟩ := ih (fun z m => prev z (.tail _ m))
    constructor
    · change (if indexKey (id x) = indexKey (id a) then some (.fresh (value a))
        else (table proto id value ys).own (indexKey (id x))) = _
      rw [ite_eq_right ne,miss]
    · let k := indexKey (id x)
      let key := indexKey (id a)
      let tail := table proto id value ys
      have h : (if k = key then (key,Descriptor.fresh (value x)) :: tail.properties
          else (key,.fresh (value a)) :: (tail.put k (.fresh (value x))).properties) =
          (key,.fresh (value a)) :: (table proto id value (ys ++ [x])).properties := by
        rw [ite_eq_right ne]
        exact congrArg ((key,.fresh (value a)) :: ·) (congrArg Object.properties next)
      exact congrArg (fun items => ({prototype:=proto,properties:=items} : Object)) h

end JsProof.Objects.Enumerate.Indexed
