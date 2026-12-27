import ObjectKeyedGate

/-!
An insertion-ordered list with explicit deleted records. A replacement
preserves its old position. Deleting clears a slot, so later insertion
can append without invalidating an ongoing scan. SameValue is equality of
our Number representation after canonicalization at the method boundary.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

structure Entry where
  key : Value
  value : Value
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Table := List (Option Entry)

def lookup (key : Value) : Table → Option Value
  | [] => none
  | none::xs => lookup key xs
  | some item::xs => if item.key = key then some item.value else lookup key xs

def size : Table → Nat
  | [] => 0
  | none::xs => size xs
  | some _::xs => size xs + 1

def write (key value : Value) : Table → Table
  | [] => [some ⟨key,value⟩]
  | none::xs => none::write key value xs
  | some item::xs =>
    if item.key = key then some ⟨key,value⟩::xs
    else some item::write key value xs

def erase (key : Value) : Table → Table
  | [] => []
  | none::xs => none::erase key xs
  | some item::xs =>
    if item.key = key then none::xs
    else some item::erase key xs

def clear : Table → Table
  | [] => []
  | _::xs => none::clear xs

def elements : Table → List Entry
  | [] => []
  | none::xs => elements xs
  | some item::xs => item::elements xs

variable {xs ys : Table} {k j v w : Value} {e : Entry}

theorem size_elements (xs : Table) : size xs = (elements xs).length := by
  induction xs with
  | nil => rfl
  | cons slot _ ih =>
    cases slot with
    | none => exact ih
    | some e => exact congrArg Nat.succ ih

theorem lookup_write (k v : Value) (xs : Table) : lookup k (write k v xs) = some v := by
  induction xs with
  | nil => rw [write,lookup,ite_eq_left (by rfl)]
  | cons slot _ ih =>
    cases slot with
    | none => exact ih
    | some e =>
      rw [write]
      split
      · rw [lookup,ite_eq_left (by rfl)]
      next ne => rw [lookup,ite_eq_right ne,ih]

theorem lookup_write_other (diff : j ≠ k) (v : Value) (xs : Table) :
    lookup j (write k v xs) = lookup j xs := by
  induction xs with
  | nil => rw [write,lookup,lookup,ite_eq_right (show ¬k = j from Ne.symm diff)];rfl
  | cons slot _ ih =>
    cases slot with
    | none => exact ih
    | some e =>
      rw [write]
      split
      next eq =>
        have miss : e.key ≠ j := fun h => diff (h.symm.trans eq)
        rw [lookup,lookup,ite_eq_right miss,ite_eq_right (show ¬k = j from Ne.symm diff)]
      next => rw [lookup,lookup,ih]

theorem lookup_erase_other (diff : j ≠ k) (xs : Table) :
    lookup j (erase k xs) = lookup j xs := by
  induction xs with
  | nil => rfl
  | cons slot _ ih =>
    cases slot with
    | none => exact ih
    | some e =>
      rw [erase]
      split
      next eq =>
        have miss : e.key ≠ j := fun h => diff (h.symm.trans eq)
        rw [lookup,lookup,ite_eq_right miss]
      next => rw [lookup,lookup,ih]

theorem append_fresh (absent : lookup k xs = none) (v : Value) :
    write k v xs = xs ++ [some ⟨k,v⟩] := by
  induction xs with
  | nil => rfl
  | cons slot _ ih =>
    cases slot with
    | none => exact congrArg (none :: ·) (ih absent)
    | some e =>
      rw [lookup] at absent
      split at absent
      · cases absent
      next miss => rw [write,ite_eq_right miss,ih absent,List.cons_append]

theorem erase_absent (absent : lookup k xs = none) : erase k xs = xs := by
  induction xs with
  | nil => rfl
  | cons slot _ ih =>
    cases slot with
    | none => exact congrArg (none :: ·) (ih absent)
    | some e =>
      rw [lookup] at absent
      split at absent
      · cases absent
      next miss => rw [erase,ite_eq_right miss,ih absent]

theorem existing (present : lookup k xs = some v) (w : Value) :
    ∃ pre post, lookup k pre = none ∧
      xs = pre ++ some ⟨k,v⟩ :: post ∧
      write k w xs = pre ++ some ⟨k,w⟩ :: post ∧
      erase k xs = pre ++ none :: post := by
  induction xs with
  | nil => cases present
  | cons slot xs ih =>
    cases slot with
    | none =>
      obtain ⟨pre,post,absent,rfl,new,del⟩ := ih present
      exact ⟨none::pre,post,absent,rfl,congrArg (none :: ·) new,congrArg (none :: ·) del⟩
    | some e =>
      rw [lookup] at present
      split at present
      next eq =>
        cases e
        cases eq
        cases present
        exact ⟨[],xs,rfl,rfl,by rw [write,ite_eq_left (by rfl)];rfl,
          by rw [erase,ite_eq_left (by rfl)];rfl⟩
      next diff =>
        obtain ⟨pre,post,absent,rfl,new,del⟩ := ih present
        refine ⟨some e::pre,post,?_,rfl,?_,?_⟩
        · rw [lookup,ite_eq_right diff,absent]
        · rw [write,ite_eq_right diff,new,List.cons_append]
        · rw [erase,ite_eq_right diff,del,List.cons_append]

theorem clear_result (xs : Table) :
    clear xs = List.replicate xs.length none ∧ size (clear xs) = 0 ∧
      ∀ k, lookup k (clear xs) = none := by
  induction xs with
  | nil => exact ⟨rfl,rfl,fun _ => rfl⟩
  | cons x xs ih => exact ⟨congrArg (none :: ·) ih.1,ih.2⟩

end JsProof.Objects.Keyed
