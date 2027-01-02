import PackagePruneReachEdges

/-!
A worklist over names. Each iteration removes the name it expands from
the remaining inventory. The length of that inventory suffices even for
cyclic calls. The accumulator holds each discovered name at most once.
-/
set_option backward.match.sparseCases false

namespace JsProof.PackagePrune.Work

def merge : List String → List String → List String
  | [], seen => seen
  | x :: xs, seen =>
    let result := merge xs seen
    if retained result x then result else x :: result

variable {p : Program} {seen todo xs : List String} {x : String} {n : Nat}

theorem merge_iff : x ∈ merge xs seen ↔ x ∈ xs ∨ x ∈ seen := by
  induction xs with
  | nil => exact ⟨Or.inr,fun h => h.elim (fun bad => by cases bad) id⟩
  | cons a xs ih =>
    rw [merge]
    dsimp only
    rw [List.mem_cons]
    split
    · rename_i present
      constructor
      · intro mem
        exact (ih.mp mem).imp Or.inr id
      · rintro ((rfl | prev) | old)
        · exact retained_iff.mp present
        · exact ih.mpr (.inl prev)
        · exact ih.mpr (.inr old)
    · rw [List.mem_cons,ih,or_assoc]

theorem merge_distinct (base : seen.Nodup) : (merge xs seen).Nodup := by
  induction xs with
  | nil => exact base
  | cons a xs ih =>
    rw [merge]
    dsimp only
    split
    · exact ih
    · rename_i fresh
      exact List.nodup_cons.mpr ⟨fun mem => fresh (retained_iff.mpr mem),ih⟩

def grow (p : Program) : Nat → List String → List String → List String
  | 0, _, seen => seen
  | n+1, todo, seen =>
    match seen.find? (retained todo) with
    | none => seen
    | some name =>
      grow p n (todo.filter fun id => decide (id ≠ name)) (merge (edges p name) seen)

private theorem smaller (mem : x ∈ todo) :
    (todo.filter fun id => decide (id ≠ x)).length < todo.length := by
  induction mem with
  | head tail =>
    rw [List.filter_cons,decide_eq_false (not_not_intro (Eq.refl x)),List.length_cons]
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)
  | tail y _ ih =>
    rw [List.filter_cons,List.length_cons]
    split
    · exact Nat.succ_lt_succ ih
    · exact Nat.lt_succ_of_lt ih

private theorem missed (stop : seen.find? (retained todo) = none)
    (pending : x ∈ todo) (known : x ∈ seen) : False := by
  induction known with
  | head => rw [List.find?_cons,retained_iff.mpr pending] at stop; contradiction
  | tail _ _ ih =>
    rw [List.find?_cons] at stop
    split at stop
    · contradiction
    · exact ih stop

structure Finished (p : Program) (todo seen result : List String) : Prop where
  distinct : result.Nodup
  includes : ∀ x ∈ seen, x ∈ result
  expanded : ∀ x ∈ todo, x ∈ result → ∀ y ∈ edges p x, y ∈ result

theorem finished (enough : todo.length ≤ n) (unique : seen.Nodup) :
    Finished p todo seen (grow p n todo seen) := by
  induction n generalizing todo seen with
  | zero =>
    refine ⟨unique,fun _ h => h,?_⟩
    intro x mem
    exact False.elim (Nat.not_le_of_lt (List.length_pos_of_mem mem) enough)
  | succ n ih =>
    rw [grow]
    cases hit : seen.find? (retained todo) with
    | none =>
      exact ⟨unique,fun _ h => h,fun _ mem known => False.elim (missed hit mem known)⟩
    | some name =>
      have pending : name ∈ todo := retained_iff.mp (List.find?_some hit)
      have bound := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (smaller pending) enough)
      have next := ih bound (merge_distinct (xs := edges p name) unique)
      refine ⟨next.distinct,fun x mem => next.includes x (merge_iff.mpr (.inr mem)),?_⟩
      intro x mem known y edge
      by_cases same : x = name
      · cases same
        exact next.includes y (merge_iff.mpr (.inl edge))
      · exact next.expanded x (List.mem_filter.mpr ⟨mem,decide_eq_true same⟩) known y edge

/-- No step inserts any names except the initial roots and direct callees
of previously discovered functions. This direction holds for any fuel. -/
theorem invariant {P : String → Prop} (root : ∀ x ∈ seen, P x)
    (step : ∀ x, P x → ∀ y ∈ edges p x, P y) : ∀ x ∈ grow p n todo seen, P x := by
  induction n generalizing todo seen with
  | zero => exact root
  | succ n ih =>
    rw [grow]
    cases hit : seen.find? (retained todo) with
    | none => exact root
    | some name =>
      refine ih ?_
      intro y mem
      rcases merge_iff.mp mem with edge | old
      · exact step name (root name (List.mem_of_find?_eq_some hit)) y edge
      · exact root y old

end JsProof.PackagePrune.Work
