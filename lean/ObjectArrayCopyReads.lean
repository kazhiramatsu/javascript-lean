import ObjectArrayRange

/-!
ECMA-262 (2025) §§23.1.3.33, 35 and 39. Project a copy plan to
the ordered source keys actually requested. Insertions and replacements
contribute no read. The projection applies to the complete action list.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayRange.Copying
open Values

def keys : List Action → List Nat
  | [] => []
  | .dense _ _ k _ :: rest => k :: keys rest
  | .create .. :: rest | .edit .. :: rest | .exchange .. :: rest => keys rest

def direct : Action → Bool
  | .dense .. | .create .. => true
  | _ => false

theorem append (a b : List Action) : keys (a ++ b) = keys a ++ keys b := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [List.cons_append,keys,ih]

theorem dense (source target : Nat) (f g : Nat → Nat) (xs : List Nat) :
    keys (xs.map fun k => .dense source target (f k) (g k)) = xs.map f ∧
      (xs.map fun k => Action.dense source target (f k) (g k)).all direct = true := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons i tail ih => rw [List.map_cons,keys,ih.1,List.map_cons]; exact ⟨rfl,ih.2⟩

theorem constants (target j : Nat) (xs : List Value) :
    keys (createMany target j xs) = [] ∧ (createMany target j xs).all direct = true := by
  induction xs generalizing j with
  | nil => exact ⟨rfl,rfl⟩
  | cons v rest ih => exact ih (j+1)

theorem backwards (source target n : Nat) :
    let jobs := (Plan.reversed source target n).script
    keys jobs = (List.range n).map (fun j => n-1-j) ∧ jobs.all direct = true :=
  dense source target (fun j => n-1-j) (fun j => j) (List.range n)

theorem spliced (p : ArrayEdit.Plan) :
    let jobs := (Plan.spliced p).script
    keys jobs = (List.range p.start).map (fun j => 0+j) ++
      (List.range p.tail).map (fun j => p.start+p.count+j) ∧ jobs.all direct = true := by
  have front := dense p.source p.target (fun j => 0+j) (fun j => 0+j) (List.range p.start)
  have middle := constants p.target p.start p.items
  have last := dense p.source p.target (fun j => p.start+p.count+j)
    (fun j => p.start+p.items.length+j) (List.range p.tail)
  dsimp only [Plan.script,reads]
  rw [append,append,front.1,middle.1,last.1,List.append_nil,
    List.all_append,List.all_append,front.2,middle.2,last.2]
  exact ⟨rfl,rfl⟩

theorem replaced (src dst n k : Nat) (v : Value) :
    let jobs := (Plan.replaced src dst n k v).script
    keys jobs = (List.range k).map (fun j => 0+j) ++
      (List.range (n-(k+1))).map (fun j => k+1+j) ∧ jobs.all direct = true := by
  have front := dense src dst (fun j => 0+j) (fun j => 0+j) (List.range k)
  have last := dense src dst (fun j => k+1+j) (fun j => k+1+j) (List.range (n-(k+1)))
  dsimp only [Plan.script,reads]
  rw [append,keys,front.1,last.1,List.all_append,front.2,List.all_cons,last.2]
  exact ⟨rfl,rfl⟩

private theorem bound {k n : Nat} (hit : k ∈ List.range n) : k < n := by
  induction n with
  | zero => cases hit
  | succ n ih =>
    rw [List.range_succ] at hit
    cases List.mem_append.mp hit with
    | inl prev => exact Nat.lt_succ_of_lt (ih prev)
    | inr last =>
      cases List.mem_singleton.mp last
      exact Nat.lt_succ_self _

private theorem source {k : Nat} {xs : List Nat} {f : Nat → Nat}
    (ok : k ∈ xs.map f) : ∃ j ∈ xs, f j = k := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    cases ok with
    | head => exact ⟨_,.head _,rfl⟩
    | tail _ found =>
      obtain ⟨_,inside,eq⟩ := ih found
      exact ⟨_,.tail _ inside,eq⟩

private theorem outside {start n k tail : Nat}
    (hit : k ∈ (List.range n).map (fun j => 0+j) ++
      (List.range tail).map (fun j => n+start+j)) : k < n ∨ n+start ≤ k := by
  cases List.mem_append.mp hit with
  | inl h =>
    obtain ⟨_,seen,rfl⟩ := source h
    rw [Nat.zero_add]
    exact .inl (bound seen)
  | inr h =>
    obtain ⟨_,_,rfl⟩ := source h
    exact .inr (Nat.le_add_right ..)

theorem omitted (p : ArrayEdit.Plan) (k : Nat) (lo : p.start ≤ k) (hi : k < p.start+p.count) :
    k ∉ keys (Plan.spliced p).script := by
  rw [(spliced p).1]
  intro hit
  exact (outside hit).elim (Nat.not_lt_of_ge lo) (Nat.not_le_of_lt hi)

theorem no_old_value (src dst n k : Nat) (v : Value) :
    k ∉ keys (Plan.replaced src dst n k v).script := by
  rw [(replaced src dst n k v).1]
  intro hit
  exact (outside hit).elim (Nat.lt_irrefl _) (Nat.not_succ_le_self k)

end JsProof.Objects.ArrayRange.Copying
