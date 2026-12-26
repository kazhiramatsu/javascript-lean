import Machine

set_option backward.match.sparseCases false

namespace JsProof

variable {p : Program} {s t u : State} {out out' : Completion} {tr tr' : History}
  {n : Nat} {op : Op} {x y : Value}

theorem truncated_iff {a b q : Int} (h : b ≠ 0) :
    Truncated a b q ↔ Int.tdiv a b = q := by
  have formula : Int.tdiv a b = signedQuotient a b (a.natAbs / b.natAbs) := by
    cases a <;> cases b <;> rfl
  rw [formula]
  constructor
  · rintro ⟨m, lo, hi, eq⟩
    rw [Nat.div_eq_of_lt_le lo hi, eq]
  · intro eq
    refine ⟨_, Nat.div_mul_le_self _ _, ?_, eq.symm⟩
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ (Int.natAbs_pos.mpr h)

theorem arithmetic_iff : Arithmetic op x y out ↔ calculate op x y = some out := by
  constructor
  · intro h
    cases h with
    | div ne q => simp [calculate, ne, (truncated_iff ne).mp q]
    | _ => rfl
  · cases op <;> cases x <;> cases y <;> simp only [calculate, Option.some.injEq, reduceCtorEq]
    all_goals try exact False.elim
    all_goals try exact fun h => h ▸ (by constructor)
    split
    next hz => subst_vars; exact fun h => (Option.some.inj h) ▸ Arithmetic.zero
    next hn => exact fun h => (Option.some.inj h) ▸ Arithmetic.div hn ((truncated_iff hn).mpr rfl)

private theorem step_tick (h : Step p s t) : tick p s = some t := by
  cases h with
  | var h | call h | firstArg h | yes h | no h | andNext h | andSkip h | orNext h | orSkip h =>
    simp [tick, h]
  | strict h => cases ‹Op› <;> first | rfl | contradiction
  | apply h => simp [tick, arithmetic_iff.mp h]
  | _ => rfl

private theorem tick_step (h : tick p s = some t) : Step p s t := by
  cases s with
  | eval env e k tr =>
    cases e with
    | var x i =>
      cases a : env.lookup x <;> simp [tick, a] at h
      subst t; exact .var a
    | call name i args =>
      cases a : lookup p name <;> cases args <;> simp [tick, a] at h
      · subst t; exact .call a
      · subst t; exact .firstArg a
    | _ => simp only [tick, Option.some.injEq] at h; subst t; constructor
  | resume c k tr =>
    cases k with
    | nil => simp [tick] at h
    | cons fr k =>
      cases c with
      | rangeError => exact (Option.some.inj h) ▸ Step.abrupt
      | ret v =>
        cases fr with
        | neg => cases v <;> simp [tick] at h; subst t; exact .negative
        | bind => simp [tick] at h; subst t; exact .localValue
        | arg f rev rest env =>
          cases rest <;> simp only [tick, Option.some.injEq] at h <;> subst t <;> constructor
        | branch =>
          cases a : v.truth <;> simp [tick,a] at h <;> subst t
          · exact .no a
          · exact .yes a
        | right op w =>
          cases a : calculate op w v <;> simp [tick,a] at h
          subst t; exact .apply (arithmetic_iff.mpr a)
        | left op =>
          cases op with
          | andOp =>
            cases a : v.truth <;> simp [tick,a] at h <;> subst t
            · exact .andSkip a
            · exact .andNext a
          | orOp =>
            cases a : v.truth <;> simp [tick,a] at h <;> subst t
            · exact .orNext a
            · exact .orSkip a
          | _ => simp [tick] at h; subst t; exact .strict rfl

theorem tick_spec : Step p s t ↔ tick p s = some t := ⟨step_tick, tick_step⟩

theorem step_deterministic (a : Step p s t) (b : Step p s u) : t = u :=
  Option.some.inj ((step_tick a).symm.trans (step_tick b))

private theorem stopped {fallback : Attempt} (h : stop s fallback = .done out tr)
    (hne : fallback ≠ .done out tr) : Exec p s out tr := by
  cases s with
  | eval => exact False.elim (hne h)
  | resume c k calls =>
    cases k with
    | nil => simp [stop] at h; obtain ⟨rfl,rfl⟩ := h; exact .refl
    | cons => exact False.elim (hne h)

theorem sound (h : run p n s = .done out tr) : Exec p s out tr := by
  induction n generalizing s with
  | zero => exact stopped (fallback := .exhausted) h (by intro he; cases he)
  | succ n ih =>
    rw [run] at h
    cases a : tick p s with
    | none => rw [a] at h; exact stopped (fallback := .stuck) h (by intro he; cases he)
    | some t => rw [a] at h; exact Path.more (tick_step a) (ih h)

theorem complete (h : Exec p s out tr) : ∃ k, ∀ n ≥ k, run p n s = .done out tr := by
  unfold Exec at h
  generalize ht : State.resume out [] tr = last at h
  induction h with
  | refl =>
    subst_vars
    exact ⟨0, fun n _ => by cases n <;> rfl⟩
  | more step _ ih =>
    obtain ⟨k, hk⟩ := ih ht
    refine ⟨k+1, ?_⟩
    rintro (_ | n) hn
    · contradiction
    · rw [run, step_tick step]
      exact hk n (Nat.le_of_succ_le_succ hn)

theorem deterministic (a : Exec p s out tr) (b : Exec p s out' tr') : out = out' ∧ tr = tr' := by
  obtain ⟨i, hi⟩ := complete a
  obtain ⟨j, hj⟩ := complete b
  exact Attempt.done.inj ((hi (max i j) (Nat.le_max_left i j)).symm.trans
    (hj (max i j) (Nat.le_max_right i j)))

theorem run_mono (h : run p n s = .done out tr) (le : n ≤ m) :
    run p m s = .done out tr := by
  induction n generalizing s m with
  | zero =>
    cases s with
    | eval => contradiction
    | resume c k calls =>
      cases k with
      | nil => cases m <;> exact h
      | cons => contradiction
  | succ n ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      rw [run] at h ⊢
      cases a : tick p s <;> rw [a] at h
      · exact h
      · exact ih h (Nat.le_of_succ_le_succ le)

-- Even when the final result is an exception, all entries in every
-- reachable prefix must appear in the terminal history.
theorem prefix_exec (prefixPath : Path p s t) (finished : Exec p s out tr) :
    Exec p t out tr := by
  induction prefixPath with
  | refl => exact finished
  | more step _ ih =>
    cases finished with
    | refl => cases step
    | more next rest =>
      cases step_deterministic step next
      exact ih rest

theorem history_mono (path : Path p s t) (mem : call ∈ s.history) : call ∈ t.history := by
  induction path with
  | refl => exact mem
  | more step _ ih =>
    apply ih
    cases step <;> first | exact mem | exact List.mem_cons_of_mem _ mem

end JsProof
