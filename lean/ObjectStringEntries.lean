import ObjectStringExotic

/-! Relate the eager wrapper in Object.assign and ToObject to the
on-demand indexed properties of String exotic objects. Ordinary
properties have priority. The representation invariant excludes
a second descriptor for an in-range UTF-16 position. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.StringIndex
open Values
open Assign (indexKey lengthKey stringEntries)
open Arrays (maxLength)

def material (n : Nat) (s : Text) (o : Object) : Object :=
  {o with properties := stringEntries n s ++ o.properties}

theorem front (n u : Nat) (s : Text) (o : Object) (k : Key) :
    (material n (u :: s) o).own k =
      if k = indexKey n then some (data u) else (material (n+1) s o).own k := rfl

private theorem step_size {n : Nat} {s : Text} {u : Nat}
    (size : n + (u :: s).length ≤ maxLength) : n+1 + s.length ≤ maxLength := by
  rw [Nat.succ_add]
  exact size

theorem hit (o : Object) {s : Text} {n i : Nat}
    (size : n + s.length ≤ maxLength) (h : i < s.length) :
    (material n s o).own (indexKey (n+i)) = some (data s[i]) := by
  induction s generalizing n i with
  | nil => cases h
  | cons u s ih =>
    have big := Nat.lt_of_lt_of_le (Nat.add_lt_add_left h n) size
    have small := Nat.lt_of_le_of_lt (Nat.le_add_right n i) big
    rw [front]
    cases i with
    | zero => exact ite_eq_left (Eq.refl (indexKey n))
    | succ i =>
      have ne : indexKey (n+i.succ) ≠ indexKey n := fun eq =>
        Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ i))
          (Arrays.indexKey_injective big small eq)
      rw [ite_eq_right ne,Nat.add_succ n i,← Nat.succ_add n i]
      exact ih (step_size size) (Nat.lt_of_succ_lt_succ h)

theorem miss (o : Object) {s : Text} {n : Nat} {k : Key}
    (outside : ∀ i, i < s.length → k ≠ indexKey (n+i)) :
    (material n s o).own k = o.own k := by
  induction s generalizing n with
  | nil => rfl
  | cons u s ih =>
    have ne : k ≠ indexKey n := outside 0 (Nat.zero_lt_succ _)
    rw [front,ite_eq_right ne]
    apply ih
    intro i h
    rw [Nat.succ_add n i,← Nat.add_succ n i]
    exact outside i.succ (Nat.succ_lt_succ h)

def own (s : Text) (o : Object) (k : Key) : Option Descriptor :=
  match o.own k with
  | some d => some d
  | none => property s k

def Separate (s : Text) (o : Object) : Prop :=
  ∀ i, i < s.length → o.own (indexKey i) = none

theorem agrees {s : Text} {o : Object} (size : s.length ≤ maxLength)
    (ok : Separate s o) (k : Key) : (material 0 s o).own k = own s o k := by
  rw [own]
  cases indexRead : property s k with
  | none =>
    rw [miss o (by
      intro i h
      rw [Nat.zero_add]
      exact (absent size).mp indexRead i h)]
    cases o.own k <;> rfl
  | some d =>
    obtain ⟨i,h,rfl,rfl⟩ := (property_iff size).mp indexRead
    have initial := hit (n := 0) o (by rw [Nat.zero_add]; exact size) h
    rw [Nat.zero_add] at initial
    rw [ok i h,initial]

def base (proto : Option ObjectId) (s : Text) : Object :=
  {prototype := proto,properties :=
    [(lengthKey,.data (.primitive (.number (Number.ofNat s.length))) false false false)]}

theorem base_separate {s : Text} (size : s.length ≤ maxLength) (proto : Option ObjectId) :
    Separate s (base proto s) := by
  intro i h
  change (if indexKey i = lengthKey then some _ else none) = _
  exact ite_eq_right (Arrays.indexKey_not_length (Nat.lt_of_lt_of_le h size))

theorem wrapper {s : Text} {o : Object} {proto : Value → Option ObjectId}
    (allocated : Assign.wrapper proto (.primitive (.text s)) = some o) (k : Key) :
    o.own k = own s (base (proto (.primitive (.text s))) s) k := by
  rw [Assign.wrapper] at allocated
  split at allocated
  next ok =>
    cases allocated
    exact agrees ok.1 (base_separate ok.1 _) k
  next => cases allocated

end JsProof.Objects.StringIndex
