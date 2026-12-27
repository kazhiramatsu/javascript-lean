import ObjectArraySortScan

/-! Mutating sort writes the sorted values before deleting the trailing
indices. A copying sort issues only CreateDataPropertyOrThrow operations.
The number of write actions is the original length in either case. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArraySort

variable {S : Type} {ops : Ops S} {p : Plan} {h t : Heap S} {k n : Nat}
  {a b : List Value}

theorem step_size (ok : advance ops p h k a = some (.normal b,t)) :
    b.length ≤ a.length+1 ∧ (p.method = .toSorted → b.length = a.length+1) := by
  rw [advance] at ok
  cases mode : p.method with
  | sort =>
    rw [mode] at ok
    obtain ⟨⟨reply,u⟩,_,done⟩ := Assign.map_some ok
    cases reply with
    | typeError | throwValue => cases done
    | normal slot =>
      cases slot with
      | none =>
        cases done
        exact ⟨Nat.le_succ _,fun bad => nomatch bad⟩
      | some v =>
        cases done
        rw [List.length_append]
        exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | toSorted =>
    rw [mode] at ok
    obtain ⟨⟨reply,u⟩,_,done⟩ := Assign.map_some ok
    cases reply with
    | typeError | throwValue => cases done
    | normal v =>
      cases done
      rw [List.length_append]
      exact ⟨Nat.le_refl _,fun _ => rfl⟩

theorem sizes (read : Visits ops p h k a (.normal b,t) n) :
    b.length ≤ a.length+n ∧ (p.method = .toSorted → b.length = a.length+n) := by
  generalize eq : (Completion.normal b,t) = out at read
  induction read with
  | done => cases eq; exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | typeError | thrown => cases eq
  | more _ step _ ih =>
    have tail := ih eq
    have head := step_size step
    have swap (x y : Nat) : x + y.succ = x + 1 + y := by rw [Nat.succ_eq_add_one,Nat.add_comm y 1,Nat.add_assoc]
    rw [swap]
    exact ⟨Nat.le_trans tail.1 (Nat.add_le_add_right head.1 _),
      fun m => (tail.2 m).trans (congrArg (· + _) (head.2 m))⟩

def puts (i start : Nat) : List Value → List ArrayRange.Action
  | [] => []
  | v :: vs => .edit (.put i start v) :: puts i (start+1) vs

def deletions (i start count : Nat) : List ArrayRange.Action :=
  (List.range count).map fun j => .edit (.erase i (start+j))

def script (p : Plan) (vs : List Value) : List ArrayRange.Action :=
  match p.method with
  | .sort => puts p.target 0 vs ++ deletions p.target vs.length (p.length-vs.length)
  | .toSorted => ArrayRange.createMany p.target 0 vs

theorem put_count (i j : Nat) (vs : List Value) : (puts i j vs).length = vs.length := by
  induction vs generalizing j with
  | nil => rfl
  | cons v vs ih => exact congrArg Nat.succ (ih _)

theorem action_count {vs : List Value} (read : Visits ops p h 0 [] (.normal b,t) n)
    (order : Ordered p.key b vs) : (script p vs).length = p.length := by
  obtain ⟨upper,copy⟩ := sizes read
  simp only [List.length_nil,Nat.zero_add,normal_count read,Nat.sub_zero] at upper copy
  rw [script]
  split
  · rw [List.length_append,put_count,deletions,List.length_map,List.length_range,order.length]
    exact Nat.add_sub_of_le upper
  · next mode => rw [ArrayRange.created_count,order.length,copy mode]

end JsProof.Objects.ArraySort
