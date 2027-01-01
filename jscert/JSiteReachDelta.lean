import JSiteReach

/-!
An exact account of the addresses added between two snapshots.
The counter excludes all later tickets in both regions. At earlier
tickets, occupancy in one region rules out occupancy in the other.
No assumption is made about the contents of the allocated records.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Heap
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {root s : T} {base : Watch} {n m i : Nat}

def Additional (root s : T) (i : Nat) :=
  ¬ Bound (root.atN 0) (address i) ∧ ¬ Bound (root.atN 1) (index i) ∧
  ((Bound (s.atN 0) (address i) ∧ ¬ Bound (s.atN 1) (index i)) ∨
   (Bound (s.atN 1) (index i) ∧ ¬ Bound (s.atN 0) (address i)))

theorem additional_iff (a : Allocation root n) (b : Allocation s m) :
    Additional root s i ↔ n ≤ i ∧ i < m := by
  constructor
  · rintro ⟨no,ne,yes⟩
    constructor
    · apply Nat.le_of_not_gt
      intro lt
      cases i with
      | zero => exact ne a.global
      | succ i => exact no ((a.issued _ (Nat.zero_lt_succ _) lt).mpr ne)
    · apply Nat.lt_of_not_ge
      intro ge
      rcases yes with ⟨obj,_⟩|⟨env,_⟩
      · exact b.future_object ge obj
      · exact b.future_env ge env
  · rintro ⟨lo,hi⟩
    have split := b.issued i (Nat.lt_of_lt_of_le a.positive lo) hi
    refine ⟨a.future_object lo,a.future_env lo,?_⟩
    by_cases env : Bound (s.atN 1) (index i)
    · exact .inr ⟨env,fun obj => split.mp obj env⟩
    · exact .inl ⟨split.mpr env,env⟩

theorem Retains.objects_iff (h : Retains base s) (a : Allocation base.root n) (b : Allocation s m) (k : T) :
    Bound (s.atN 0) k ↔ Bound (base.root.atN 0) k ∨
      ∃ i, n ≤ i ∧ i < m ∧ k = address i ∧ ¬ Bound (s.atN 1) (index i) := by
  constructor
  · intro mem
    rcases b.objectKeys k mem with ⟨j,lt,rfl⟩|⟨i,pos,lt,rfl⟩
    · exact .inl (a.preallocated j lt)
    · have excluded := (b.issued i pos lt).mp mem
      by_cases old : i < n
      · exact .inl ((a.issued i pos old).mpr (fun live => excluded (h.environments _ live)))
      · exact .inr ⟨i,Nat.le_of_not_gt old,lt,rfl,excluded⟩
  · rintro (mem|⟨i,lo,hi,rfl,excluded⟩)
    · exact h.objects _ mem
    · exact (b.issued i (Nat.lt_of_lt_of_le a.positive lo) hi).mpr excluded

theorem Retains.environments_iff (h : Retains base s) (a : Allocation base.root n)
    (b : Allocation s m) (k : T) :
    Bound (s.atN 1) k ↔ Bound (base.root.atN 1) k ∨
      ∃ i, n ≤ i ∧ i < m ∧ k = index i ∧ ¬ Bound (s.atN 0) (address i) := by
  constructor
  · intro mem
    obtain ⟨i,lt,rfl⟩ := b.envKeys k mem
    cases i with
    | zero => exact .inl a.global
    | succ i =>
      have excluded : ¬ Bound (s.atN 0) (address (i+1)) :=
        fun obj => (b.issued _ (Nat.zero_lt_succ i) lt).mp obj mem
      by_cases old : i+1 < n
      · have ne : ¬¬ Bound (base.root.atN 1) (index (i+1)) := by
          intro missing
          exact excluded (h.objects _ ((a.issued _ (Nat.zero_lt_succ i) old).mpr missing))
        exact .inl (Classical.byContradiction ne)
      · exact .inr ⟨i+1,Nat.le_of_not_gt old,lt,rfl,excluded⟩
  · rintro (mem|⟨i,lo,hi,rfl,excluded⟩)
    · exact h.environments _ mem
    · exact Classical.byContradiction fun missing =>
        excluded ((b.issued i (Nat.lt_of_lt_of_le a.positive lo) hi).mpr missing)

def SameKeys (root s : T) :=
  (∀ k, Bound (root.atN 0) k ↔ Bound (s.atN 0) k) ∧
  (∀ k, Bound (root.atN 1) k ↔ Bound (s.atN 1) k)

theorem Retains.same_iff (h : Retains base s) (a : Allocation base.root n) (b : Allocation s m) :
    SameKeys base.root s ↔ n = m := by
  constructor
  · intro keys
    exact Nat.le_antisymm (clock_of_allocation a b h.objects h.environments)
      (clock_of_allocation b a (fun k => (keys.1 k).mpr) (fun k => (keys.2 k).mpr))
  · rintro rfl
    constructor
    · intro k
      rw [h.objects_iff a b]
      exact ⟨Or.inl,fun e => e.elim id (fun ⟨_,le,lt,_⟩ => (Nat.not_lt.mpr le lt).elim)⟩
    · intro k
      rw [h.environments_iff a b]
      exact ⟨Or.inl,fun e => e.elim id (fun ⟨_,le,lt,_⟩ => (Nat.not_lt.mpr le lt).elim)⟩

end JsProof.JSCert.Typed.Reach
