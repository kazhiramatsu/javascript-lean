import ObjectHasInstance

/-! The membership walk of OrdinaryHasInstance, with an explicit
[[GetPrototypeOf]] method. Each step uses the heap returned by the
preceding call, including abrupt completions. Fuel only limits the
executable search. The relation and its uniqueness do not use fuel. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.HasInstance

abbrev Read (S : Type) := Heap S → ObjectId → Option (Outcome S (Option ObjectId))

variable {S : Type}

def follow (read : Read S) (p : ObjectId) : Nat → Heap S → ObjectId → Option (Outcome S Bool)
  | 0,_,_ => none
  | n+1,h,i => do
    match ← read h i with
    | (.typeError,t) => some (.typeError,t)
    | (.throwValue e,t) => some (.throwValue e,t)
    | (.normal none,t) => some (.normal false,t)
    | (.normal (some j),t) =>
      if j == p then some (.normal true,t) else follow read p n t j

inductive Visited (read : Read S) (p : ObjectId) :
    Heap S → ObjectId → Outcome S Bool → Prop where
  | fault : read h i = some (.typeError,t) → Visited read p h i (.typeError,t)
  | thrown : read h i = some (.throwValue e,t) → Visited read p h i (.throwValue e,t)
  | absent : read h i = some (.normal none,t) → Visited read p h i (.normal false,t)
  | found : read h i = some (.normal (some p),t) → Visited read p h i (.normal true,t)
  | link : read h i = some (.normal (some j),t) → j ≠ p →
      Visited read p t j out → Visited read p h i out

variable {read : Read S} {p i j : ObjectId} {h t : Heap S} {n : Nat}
  {out other : Outcome S Bool}

theorem visited (ok : follow read p n h i = some out) : Visited read p h i out := by
  induction n generalizing h i with
  | zero => cases ok
  | succ n ih =>
    rw [follow] at ok
    obtain ⟨⟨result,state⟩,step,tail⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | typeError => cases tail; exact .fault step
    | throwValue => cases tail; exact .thrown step
    | normal v =>
      cases v with
      | none => cases tail; exact .absent step
      | some parent =>
        by_cases eq : parent = p
        · subst parent
          dsimp only at tail
          rw [ite_eq_left (show (p == p) = true from Nat.beq_refl _)] at tail
          cases tail
          exact .found step
        · dsimp only at tail
          rw [ite_eq_right (fun (b : (parent == p) = true) => eq (Nat.eq_of_beq_eq_true b))] at tail
          exact .link step eq (ih tail)

theorem Visited.enough (seen : Visited read p h i out) :
    ∃ bound, ∀ n ≥ bound, follow read p n h i = some out := by
  induction seen with
  | fault step | thrown step | absent step =>
    refine ⟨1,?_⟩
    rintro (_|n) le
    · exact False.elim (Nat.not_succ_le_zero _ le)
    · rw [follow,step]; rfl
  | found step =>
    refine ⟨1,?_⟩
    rintro (_|n) le
    · exact False.elim (Nat.not_succ_le_zero _ le)
    · rw [follow,step]
      change (if p == p then some _ else _) = _
      rw [ite_eq_left (show (p == p) = true from Nat.beq_refl _)]
  | @link _ _ _ j _ step ne _ ih =>
    obtain ⟨bound,ok⟩ := ih
    refine ⟨bound+1,?_⟩
    rintro (_|n) le
    · exact False.elim (Nat.not_succ_le_zero _ le)
    · rw [follow,step]
      change (if j == p then some _ else _) = _
      rw [ite_eq_right (fun (b : (j == p) = true) => ne (Nat.eq_of_beq_eq_true b))]
      exact ok n (Nat.le_of_succ_le_succ le)

theorem follow_iff : (∃ n, follow read p n h i = some out) ↔ Visited read p h i out := by
  constructor
  · rintro ⟨_,ok⟩; exact visited ok
  · intro proof
    obtain ⟨n,ok⟩ := proof.enough
    exact ⟨n,ok n (Nat.le_refl _)⟩

theorem Visited.unique (a : Visited read p h i out) (b : Visited read p h i other) :
    out = other := by
  obtain ⟨n,left⟩ := a.enough
  obtain ⟨m,right⟩ := b.enough
  exact Option.some.inj ((left _ (Nat.le_max_left n m)).symm.trans
    (right _ (Nat.le_max_right n m)))

theorem inherited_exception {e s} (first : read h i = some (.normal (some j),t))
    (miss : j ≠ p) (trap : read t j = some (.throwValue e,s)) :
    Visited read p h i (.throwValue e,s) :=
  .link first miss (.thrown trap)

end JsProof.Objects.HasInstance
