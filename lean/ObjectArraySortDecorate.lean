import ObjectArraySortStable
import ObjectArrayRange

/-! For values collected by SortIndexedProperties in strictly increasing
source order, attach occurrence ranks. Equal-key occurrences retain the
same order even if they came from different indices separated by holes. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArraySort

abbrev Keyer := Value → Option SortKey

def decorate (key : Keyer) : Nat → List Value → Option (List Entry)
  | _,[] => some []
  | i,v :: vs => do
    let k ← key v
    let tail ← decorate key (i+1) vs
    return ⟨k,i,v⟩ :: tail

def sorted (key : Keyer) (vs : List Value) : Option (List Value) :=
  (decorate key 0 vs).map fun xs => (order xs).map Entry.value

def Ordered (key : Keyer) (vs result : List Value) :=
  ∃ xs ys, decorate key 0 vs = some xs ∧ Stable xs ys ∧ ys.map Entry.value = result

variable {key : Keyer} {i : Nat} {vs result : List Value} {xs : List Entry}

theorem decorated (h : decorate key i vs = some xs) :
    xs.map Entry.value = vs ∧ xs.Pairwise Earlier ∧
    ∀ x ∈ xs, i ≤ x.index ∧ key x.value = some x.key := by
  induction vs generalizing i xs with
  | nil =>
    cases h
    exact ⟨rfl,.nil,fun _ hx => nomatch hx⟩
  | cons v vs ih =>
    rw [decorate] at h
    obtain ⟨k,hk,tailOK⟩ := Assign.bind_some_iff.mp h
    obtain ⟨tail,ht,ok⟩ := Assign.bind_some_iff.mp tailOK
    cases ok
    obtain ⟨mapped,ordered,entries⟩ := ih ht
    refine ⟨congrArg (List.cons v) mapped, .cons (fun z hz => (entries z hz).1) ordered, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq | t
    · subst x
      exact ⟨Nat.le_refl _,hk⟩
    · have a := entries x t
      exact ⟨Nat.le_of_succ_le a.1,a.2⟩

theorem sorted_iff : sorted key vs = some result ↔ Ordered key vs result := by
  constructor
  · intro run
    unfold sorted at run
    cases hk : decorate key 0 vs with
    | none => rw [hk] at run; cases run
    | some xs =>
      rw [hk] at run
      exact ⟨xs,_,hk,ordered (decorated hk).2.1,Option.some.inj run⟩
  · rintro ⟨xs,ys,hk,stable,eq⟩
    unfold sorted
    rw [hk,Option.map_some,(stable_iff (decorated hk).2.1).mpr stable,eq]

theorem Ordered.unique {other : List Value} (a : Ordered key vs result)
    (b : Ordered key vs other) : result = other :=
  Option.some.inj (sorted_iff.mpr a |>.symm.trans (sorted_iff.mpr b))

theorem values_perm {ys : List Entry} (same : xs.Perm ys) :
    (xs.map Entry.value).Perm (ys.map Entry.value) := by
  induction same with
  | nil => exact .nil
  | cons _ _ ih => exact .cons _ ih
  | swap _ _ _ => exact .swap _ _ _
  | trans _ _ a b => exact a.trans b

theorem Ordered.perm (h : Ordered key vs result) : result.Perm vs := by
  obtain ⟨xs,ys,hk,stable,rfl⟩ := h
  exact (decorated hk).1 ▸ values_perm stable.1

theorem Ordered.length (h : Ordered key vs result) : result.length = vs.length := by
  have same := h.perm
  clear h
  induction same with
  | nil | swap => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih
  | trans _ _ a b => exact a.trans b

end JsProof.Objects.ArraySort
