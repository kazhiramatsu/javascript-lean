import ValueCost

/- Exact costs from intermediate states. The continuation is part of the
   state, so reaching the result of a subtree and finishing the whole run
   are intentionally separate milestones. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

variable {A V : Type} {s : Interpreter A V} {x y : State A V}
  {m n : Nat} {o : Output V}

def Interpreter.finishFrames (s : Interpreter A V) : List (Frame A) → Output V → Output V × Nat
  | [], v => (v, 0)
  | .neg :: k, v =>
    let tail := s.finishFrames k (v.invert s.boolean)
    (tail.1, tail.2 + 1)
  | .logical op b :: k, v =>
    let next := if op.takesRight v then s.measured b else (v, 0)
    let tail := s.finishFrames k next.1
    (tail.1, next.2 + tail.2 + 1)
  | .branch a b :: k, v =>
    let next := match v.test with
      | none => (v, 0)
      | some true => s.measured a
      | some false => s.measured b
    let tail := s.finishFrames k next.1
    (tail.1, next.2 + tail.2 + 1)

def Interpreter.remaining (s : Interpreter A V) : State A V → Output V × Nat
  | .resume v k => s.finishFrames k v
  | .visit e k =>
    let next := s.measured e
    let tail := s.finishFrames k next.1
    (tail.1, next.2 + tail.2)

theorem remaining_entry (s : Interpreter A V) (e : Tree A) :
    s.remaining (.visit e []) = (s.eval e, s.cost e) := by
  change ((s.measured e).1, s.cost e) = _
  rw [Interpreter.measured_eval]

private theorem measured_run (s : Interpreter A V) (e : Tree A) (k : List (Frame A)) :
    Ticks s (s.measured e).2 (.visit e k) (.resume (s.measured e).1 k) := by
  rw [Interpreter.measured_eval]
  exact evaluate_cost s e k

theorem finishFrames_ticks (s : Interpreter A V) (o : Output V) (k : List (Frame A)) :
    Ticks s (s.finishFrames k o).2 (.resume o k) (.resume (s.finishFrames k o).1 []) := by
  induction k generalizing o with
  | nil => exact .refl
  | cons f k ih =>
    cases f with
    | neg => exact .more .invert (ih _)
    | logical op b =>
      rw [Interpreter.finishFrames]
      dsimp only
      cases h : op.takesRight o with
      | false =>
        simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
        exact .more (.skip h) (ih o)
      | true => exact .more (.take h) ((measured_run s b k).chain (ih _))
    | branch a b =>
      rw [Interpreter.finishFrames]
      dsimp only
      cases h : o.test with
      | none =>
        simp only [Nat.zero_add]
        exact .more (.abrupt h) (ih o)
      | some t =>
        cases t with
        | true => exact .more (.yes h) ((measured_run s a k).chain (ih _))
        | false => exact .more (.no h) ((measured_run s b k).chain (ih _))

theorem remaining_ticks (s : Interpreter A V) (x : State A V) :
    Ticks s (s.remaining x).2 x (.resume (s.remaining x).1 []) := by
  cases x with
  | resume v k => exact finishFrames_ticks s v k
  | visit e k => exact (measured_run s e k).chain (finishFrames_ticks s _ k)

theorem ticks_remaining_iff :
    Ticks s n x (.resume o []) ↔ n = (s.remaining x).2 ∧ (s.remaining x).1 = o := by
  have done := remaining_ticks s x
  constructor
  · intro run
    have eq := Nat.le_antisymm (run.minimal done.within) (done.minimal run.within)
    have actual := within_iff.mp run.within
    rw [eq] at actual
    exact ⟨eq, Option.some.inj ((within_iff.mp done.within).symm.trans actual)⟩
  · rintro ⟨rfl, rfl⟩; exact done

-- Every prefix keeps the same final outcome and consumes its exact cost.
theorem Ticks.remaining (run : Ticks s n x y) :
    (s.remaining x).2 = n + (s.remaining y).2 ∧ (s.remaining x).1 = (s.remaining y).1 := by
  have pair := ticks_remaining_iff.mp (run.chain (remaining_ticks s y))
  exact ⟨pair.1.symm, pair.2⟩

theorem Step.remaining (step : Step s x y) :
    (s.remaining x).2 = (s.remaining y).2 + 1 ∧ (s.remaining x).1 = (s.remaining y).1 := by
  have pair := ticks_remaining_iff.mp (Ticks.more step (remaining_ticks s y))
  exact ⟨pair.1.symm, pair.2⟩

theorem Ticks.minimal_to (run : Ticks s n x y) (other : Within s m x y) : n ≤ m := by
  have tail := remaining_ticks s y
  exact Nat.le_of_add_le_add_right ((run.chain tail).minimal (other.chain tail.within))

theorem stack_cost_iff (s : Interpreter A V) (e : Tree A) (k : List (Frame A)) :
    Within s n (.visit e k) (.resume (s.eval e) k) ↔ s.cost e ≤ n := by
  constructor
  · exact (evaluate_cost s e k).minimal_to
  · intro le
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
    exact (evaluate_cost s e k).within.pad extra

theorem drive_remaining_iff :
    drive s n x = some o ↔ (s.remaining x).2 ≤ n ∧ (s.remaining x).1 = o := by
  have done := remaining_ticks s x
  constructor
  · intro actual
    have le := done.minimal (within_iff.mpr actual)
    refine ⟨le, ?_⟩
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
    exact Option.some.inj ((within_iff.mp (done.within.pad extra)).symm.trans actual)
  · rintro ⟨le, rfl⟩
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
    exact within_iff.mp (done.within.pad extra)

theorem remaining_none_iff : drive s n x = none ↔ n < (s.remaining x).2 := by
  constructor
  · intro exhausted
    apply Nat.lt_of_not_ge
    intro enough
    have run := drive_remaining_iff.mpr
      (And.intro enough (rfl : (s.remaining x).1 = (s.remaining x).1))
    rw [exhausted] at run
    cases run
  · intro small
    cases run : drive s n x with
    | none => rfl
    | some out => exact False.elim (Nat.not_le_of_lt small (drive_remaining_iff.mp run).1)

end JsProof.Values
