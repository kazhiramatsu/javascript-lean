import ObjectAssignPlan
import ObjectStringNormalizeLookup
import ObjectStringCase

/-! UAX #15 recursive decomposition. Fuel limits mapping depth only,
not the number of code points. A depleted depth returns none. Every
relational derivation has a finite threshold for exact execution. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Normalization
open Casing (Points Bounded bounded_cons)

def layer (compat : Bool) (again : Points → Option Points) : Points → Option Points
  | [] => some []
  | c :: rest => do
    let children := mapping compat c
    if children = [c] then
      return c :: (← layer compat again rest)
    else
      let first ← again children
      return first ++ (← layer compat again rest)

def expand (compat : Bool) : Nat → Points → Option Points
  | 0,_ => none
  | n+1,xs => layer compat (expand compat n) xs

inductive Expanded (compat : Bool) : Points → Points → Prop where
  | nil : Expanded compat [] []
  | atom : Mapping compat c [c] → Expanded compat xs ys →
      Expanded compat (c :: xs) (c :: ys)
  | branch : Mapping compat c children → children ≠ [c] →
      Expanded compat children first → Expanded compat xs ys →
      Expanded compat (c :: xs) (first ++ ys)

variable {compat : Bool} {xs ys zs : Points}

theorem layered {again : Points → Option Points}
    (sound : ∀ {x y}, again x = some y → Expanded compat x y)
    (ok : layer compat again xs = some ys) : Expanded compat xs ys := by
  induction xs generalizing ys with
  | nil => cases ok;exact .nil
  | cons c xs ih =>
    rw [layer] at ok
    dsimp only at ok
    split at ok
    next leaf =>
      obtain ⟨tail,rest,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact .atom (mapping_iff.mp leaf) (ih rest)
    next ne =>
      obtain ⟨first,hit,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨tail,step,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .branch (mapping_iff.mp rfl) ne (sound hit) (ih step)

theorem expanded (ok : expand compat n xs = some ys) : Expanded compat xs ys := by
  induction n generalizing xs ys with
  | zero => cases ok
  | succ _ ih => exact layered ih ok

theorem Expanded.eventually (ok : Expanded compat xs ys) :
    ∃ n, ∀ k ≥ n, expand compat k xs = some ys := by
  induction ok with
  | nil =>
    refine ⟨1,?_⟩
    rintro (_|k) large
    · cases large
    · rfl
  | atom hit _ ih =>
    obtain ⟨n,all⟩ := ih
    refine ⟨n+1,?_⟩
    rintro (_|k) large
    · cases large
    · have tail := all (k+1) (Nat.le_trans (Nat.le_succ _) large)
      rw [expand] at tail
      rw [expand,layer]
      dsimp only
      rw [ite_eq_left (mapping_iff.mpr hit),tail]
      rfl
  | branch hit ne _ _ inner rest =>
    obtain ⟨a,left⟩ := inner
    obtain ⟨b,right⟩ := rest
    refine ⟨a+b+1,?_⟩
    rintro (_|k) large
    · cases large
    · have first := left k (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le_succ large))
      have tail := right (k+1) (Nat.le_trans (Nat.le_add_left _ _)
        (Nat.le_trans (Nat.le_succ _) large))
      rw [expand] at tail
      rw [expand,layer]
      dsimp only
      rw [mapping_iff.mpr hit,ite_eq_right ne,first]
      rw [tail]
      rfl

theorem expansion_iff : Expanded compat xs ys ↔ ∃ n, expand compat n xs = some ys := by
  constructor
  · intro ok
    obtain ⟨n,all⟩ := ok.eventually
    exact ⟨n,all n (Nat.le_refl _)⟩
  · rintro ⟨n,hit⟩
    exact expanded hit

theorem Expanded.unique (one : Expanded compat xs ys) (two : Expanded compat xs zs) : ys = zs := by
  obtain ⟨a,left⟩ := one.eventually
  obtain ⟨b,right⟩ := two.eventually
  exact Option.some.inj ((left (a+b) (Nat.le_add_right _ _)).symm.trans
    (right (a+b) (Nat.le_add_left _ _)))

theorem Expanded.bounded (ok : Expanded compat xs ys) (valid : Bounded xs) : Bounded ys := by
  induction ok with
  | nil => exact valid
  | atom _ _ ih =>
    rw [bounded_cons] at valid ⊢
    exact ⟨valid.1,ih valid.2⟩
  | branch hit _ _ _ inner rest =>
    rw [bounded_cons] at valid
    exact Casing.bounded_append (inner (hit.bounded valid.1)) (rest valid.2)

inductive Terminal (compat : Bool) : Points → Prop where
  | nil : Terminal compat []
  | cons : Mapping compat c [c] → Terminal compat seq → Terminal compat (c :: seq)

theorem Terminal.append (x : Terminal compat xs) (y : Terminal compat ys) :
    Terminal compat (xs ++ ys) := by
  induction x with
  | nil => exact y
  | cons hit _ ih => exact .cons hit ih

theorem Expanded.terminal (ok : Expanded compat xs ys) : Terminal compat ys := by
  induction ok with
  | nil => exact .nil
  | atom hit _ ih => exact .cons hit ih
  | branch _ _ _ _ first tail => exact first.append tail

end JsProof.Objects.Strings.Normalization
