import ObjectKeyedTable

/-!
Canonical keys, weak eligibility, unique live entries and Set's
value-only representation are inductive invariants. Deletion leaves a
hole. The slot count is stable even when no live entry remains.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

def Stored (reg : Registered) (kind : Kind) (k v : Value) : Prop :=
  keyFor reg kind k = some k ∧ (kind.paired = false → v = k)

def Valid (reg : Registered) (kind : Kind) : Table → Prop
  | [] => True
  | none::xs => Valid reg kind xs
  | some e::xs => Stored reg kind e.key e.value ∧ lookup e.key xs = none ∧ Valid reg kind xs

variable {reg : Registered} {kind : Kind} {xs ys : Table} {k j v w : Value}

theorem empty_valid (reg : Registered) (kind : Kind) : Valid reg kind [] := True.intro

theorem key_fixed (accepted : keyFor reg kind k = some j) : keyFor reg kind j = some j := by
  cases weak : kind.weak with
  | true =>
    have h := (weak_key weak).mp accepted
    cases h.2
    exact accepted
  | false =>
    rw [strong_key weak] at accepted
    cases accepted
    rw [strong_key weak,canonical_idempotent]

theorem Valid.write (ok : Valid reg kind xs) (stored : Stored reg kind k v) :
    Valid reg kind (Keyed.write k v xs) := by
  induction xs with
  | nil => exact ⟨stored,rfl,True.intro⟩
  | cons slot xs ih =>
    cases slot with
    | none => exact ih ok
    | some e =>
      rw [Keyed.write]
      split
      next eq =>
        have absent := ok.2.1
        rw [eq] at absent
        exact ⟨stored,absent,ok.2.2⟩
      next diff =>
        exact ⟨ok.1,(lookup_write_other diff _ _).trans ok.2.1,ih ok.2.2⟩

theorem Valid.erase (ok : Valid reg kind xs) (k : Value) :
    Valid reg kind (Keyed.erase k xs) := by
  induction xs with
  | nil => exact True.intro
  | cons slot xs ih =>
    cases slot with
    | none => exact ih ok
    | some e =>
      rw [Keyed.erase]
      split
      · exact ok.2.2
      next diff =>
        exact ⟨ok.1,(lookup_erase_other diff _).trans ok.2.1,ih ok.2.2⟩

theorem valid_clear (reg : Registered) (kind : Kind) (xs : Table) :
    Valid reg kind (clear xs) := by
  induction xs with
  | nil => exact True.intro
  | cons _ _ ih => exact ih

theorem Valid.lookup (ok : Valid reg kind xs) (hit : Keyed.lookup k xs = some v) :
    Stored reg kind k v := by
  induction xs with
  | nil => cases hit
  | cons slot xs ih =>
    cases slot with
    | none => exact ih ok hit
    | some e =>
      rw [Keyed.lookup] at hit
      split at hit
      next eq => cases eq;cases hit;exact ok.1
      exact ih ok.2.2 hit

theorem Valid.absent (ok : Valid reg kind xs) (k : Value) :
    Keyed.lookup k (Keyed.erase k xs) = none := by
  induction xs with
  | nil => rfl
  | cons slot xs ih =>
    cases slot with
    | none => exact ih ok
    | some e =>
      rw [Keyed.erase]
      split
      next eq => cases eq;exact ok.2.1
      next diff => rw [Keyed.lookup,ite_eq_right diff];exact ih ok.2.2

theorem Valid.reinsert (ok : Valid reg kind xs) (k v : Value) :
    Keyed.write k v (Keyed.erase k xs) = Keyed.erase k xs ++ [some ⟨k,v⟩] :=
  append_fresh (ok.absent k) v

theorem Valid.duplicate_set (ok : Valid reg kind xs) (set : kind.paired = false)
    (hit : Keyed.lookup k xs = some v) : Keyed.write k k xs = xs := by
  cases (ok.lookup hit).2 set
  obtain ⟨_,_,_,before,after,_⟩ := existing hit k
  exact after.trans before.symm

theorem size_append (xs ys : Table) : size (xs ++ ys) = size xs + size ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons slot _ ih =>
    cases slot with
    | none => exact ih
    | some e => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem insert_counts (absent : lookup k xs = none) (v : Value) :
    size (write k v xs) = size xs + 1 ∧ (write k v xs).length = xs.length + 1 := by
  rw [append_fresh absent,size_append,List.length_append]
  exact ⟨rfl,rfl⟩

theorem existing_counts (present : lookup k xs = some v) (w : Value) :
    size (write k w xs) = size xs ∧ (write k w xs).length = xs.length ∧
      size (erase k xs) + 1 = size xs ∧ (erase k xs).length = xs.length := by
  obtain ⟨_,_,_,pre,new,del⟩ := existing present w
  rw [new,del,pre]
  simp only [size_append,List.length_append,List.length_cons,size,Nat.add_assoc,true_and]

end JsProof.Objects.Keyed
