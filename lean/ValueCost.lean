import ValueMachine

/- Exact transition counts for the M2 machine. A leaf, a frame push and
   a frame pop each cost one Step. No transition is charged for observing
   a terminal state. A prototype boundary remains an Output of its own. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

variable {A V W : Type} {s : Interpreter A V} {e : Tree A}
  {x y z : State A V} {m n : Nat} {o : Output V}

-- Count and evaluate together so an operand that decides a branch is read
-- once. Only the chosen subtree contributes to the count.
def Interpreter.measured (s : Interpreter A V) : Tree A → Output V × Nat
  | .leaf a => (s.read a, 1)
  | .neg a =>
    let r := s.measured a
    (r.1.invert s.boolean, r.2 + 1 + 1)
  | .bin op a b =>
    let r := s.measured a
    let next := if op.takesRight r.1 then s.measured b else (r.1, 0)
    (next.1, r.2 + (next.2 + 1) + 1)
  | .cond c a b =>
    let r := s.measured c
    let next := match r.1.test with
      | none => (r.1, 0)
      | some true => s.measured a
      | some false => s.measured b
    (next.1, r.2 + (next.2 + 1) + 1)

def Interpreter.cost (s : Interpreter A V) (e : Tree A) : Nat :=
  (s.measured e).2

theorem Interpreter.measured_eval (s : Interpreter A V) (e : Tree A) :
    (s.measured e).1 = s.eval e := by
  induction e with
  | leaf => rfl
  | neg a ih =>
    change (s.measured a).1.invert s.boolean = _
    rw [ih, eval]
  | bin op a b left right =>
    rw [measured, eval]
    dsimp only
    rw [left]
    cases op.takesRight (s.eval a) with
    | false => rfl
    | true => exact right
  | cond c a b test yes no =>
    rw [measured, eval]
    dsimp only
    rw [test]
    cases (s.eval c).test with
    | none => rfl
    | some t =>
      cases t with
      | false => exact no
      | true => exact yes

theorem Interpreter.cost_bin (s : Interpreter A V) (op : Logical) (a b : Tree A) :
    s.cost (.bin op a b) =
      s.cost a + ((if op.takesRight (s.eval a) then s.cost b else 0) + 1) + 1 := by
  change (s.measured (.bin op a b)).2 = _
  rw [measured]
  dsimp only
  rw [measured_eval]
  cases op.takesRight (s.eval a) <;> rfl

theorem Interpreter.cost_cond (s : Interpreter A V) (c a b : Tree A) :
    s.cost (.cond c a b) = s.cost c + ((match (s.eval c).test with
      | none => 0
      | some true => s.cost a
      | some false => s.cost b) + 1) + 1 := by
  change (s.measured (.cond c a b)).2 = _
  rw [measured]
  dsimp only
  rw [measured_eval]
  cases (s.eval c).test with
  | none => rfl
  | some t => cases t <;> rfl

-- Within admits unused fuel in its reflexive case. Ticks instead counts
-- the exact number of transitions, even for a nonterminal prefix.
inductive Ticks (s : Interpreter A V) : Nat → State A V → State A V → Prop where
  | refl : Ticks s 0 first first
  | more {j : Nat} : Step s first second → Ticks s j second last → Ticks s (j+1) first last

theorem Ticks.chain (a : Ticks s n x y) (b : Ticks s m y z) : Ticks s (n+m) x z := by
  induction a with
  | refl => rw [Nat.zero_add]; exact b
  | more step _ ih => rw [Nat.succ_add]; exact .more step (ih b)

theorem Ticks.within (h : Ticks s n x y) : Within s n x y := by
  induction h with
  | refl => exact .refl
  | more step _ ih => exact .more step ih

-- Every exact prefix of the unique run fits in any terminal execution.
theorem Ticks.minimal (h : Ticks s n x y) (run : Within s m x (.resume o [])) : n ≤ m := by
  induction h generalizing m with
  | refl => exact Nat.zero_le _
  | more step _ ih =>
    cases run with
    | refl => cases step
    | more next tail =>
      cases deterministic step next
      exact Nat.succ_le_succ (ih tail)

theorem evaluate_cost (s : Interpreter A V) (e : Tree A) (k : List (Frame A)) :
    Ticks s (s.cost e) (.visit e k) (.resume (s.eval e) k) := by
  induction e generalizing k with
  | leaf a => exact .more .leaf .refl
  | neg e ih =>
    change Ticks s (s.cost e + 1 + 1) _ _
    exact .more .neg ((ih _).chain (.more .invert .refl))
  | bin op a b left right =>
    rw [Interpreter.cost_bin]
    refine .more .bin ((left _).chain ?_)
    simp only [Interpreter.eval]
    cases h : op.takesRight (s.eval a) with
    | false => exact .more (.skip h) .refl
    | true => exact .more (.take h) (right k)
  | cond c a b test yes no =>
    rw [Interpreter.cost_cond]
    refine .more .cond ((test _).chain ?_)
    simp only [Interpreter.eval]
    cases h : (s.eval c).test with
    | none => exact .more (.abrupt h) .refl
    | some t =>
      cases t with
      | true => exact .more (.yes h) (yes k)
      | false => exact .more (.no h) (no k)

theorem cost_le_bound (s : Interpreter A V) (e : Tree A) : s.cost e ≤ e.bound :=
  (evaluate_cost s e []).minimal (evaluate s e [])

theorem cost_pos (s : Interpreter A V) (e : Tree A) : 0 < s.cost e := by
  cases e with
  | leaf | neg => exact Nat.succ_pos _
  | bin => rw [Interpreter.cost_bin]; exact Nat.succ_pos _
  | cond => rw [Interpreter.cost_cond]; exact Nat.succ_pos _

theorem ticks_cost_iff :
    Ticks s n (.visit e []) (.resume o []) ↔ n = s.cost e ∧ s.eval e = o := by
  constructor
  · intro run
    have exactRun := evaluate_cost s e []
    exact ⟨Nat.le_antisymm (run.minimal exactRun.within) (exactRun.minimal run.within),
      exec_iff.mp ⟨_, run.within⟩⟩
  · rintro ⟨rfl, rfl⟩
    exact evaluate_cost s e []

theorem within_cost_iff :
    Within s n (.visit e []) (.resume o []) ↔ s.cost e ≤ n ∧ s.eval e = o := by
  constructor
  · intro run
    exact ⟨(evaluate_cost s e []).minimal run, exec_iff.mp ⟨_, run⟩⟩
  · rintro ⟨le, rfl⟩
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
    exact (evaluate_cost s e []).within.pad extra

theorem drive_cost_iff :
    drive s n (.visit e []) = some o ↔ s.cost e ≤ n ∧ s.eval e = o :=
  within_iff.symm.trans within_cost_iff

theorem drive_none_iff : drive s n (.visit e []) = none ↔ n < s.cost e := by
  constructor
  · intro exhausted
    apply Nat.lt_of_not_ge
    intro large
    have done := drive_cost_iff.mpr (And.intro large (rfl : s.eval e = s.eval e))
    rw [exhausted] at done
    cases done
  · intro small
    cases run : drive s n (.visit e []) with
    | none => rfl
    | some out => exact False.elim (Nat.not_le_of_lt small (drive_cost_iff.mp run).1)

theorem drive_at_cost (s : Interpreter A V) (e : Tree A) :
    drive s (s.cost e) (.visit e []) = some (s.eval e) :=
  drive_cost_iff.mpr ⟨Nat.le_refl _, rfl⟩

theorem drive_one_short (s : Interpreter A V) (e : Tree A) :
    drive s (s.cost e - 1) (.visit e []) = none :=
  drive_none_iff.mpr (Nat.sub_lt (cost_pos s e) (by decide))

-- Changing the payload while preserving reads and Boolean observations
-- preserves costs, including both abrupt and skipped branches.
theorem Interpreter.map_cost {t : Interpreter A W} (f : V → W)
    {p : A → Bool} (reads : ∀ a, p a = true → t.read a = (s.read a).map f)
    (booleans : t.boolean = f ∘ s.boolean) (ok : e.all p = true) :
    t.cost e = s.cost e := by
  induction e with
  | leaf => rfl
  | neg a ih =>
    change t.cost a + 1 + 1 = s.cost a + 1 + 1
    rw [ih ok]
  | bin op a b left right =>
    rw [Tree.all, Bool.and_eq_true] at ok
    rw [cost_bin, cost_bin, left ok.1, right ok.2, map_eval f reads booleans ok.1,
      Logical.map_takesRight]
  | cond c a b test yes no =>
    rw [Tree.all, Bool.and_eq_true, Bool.and_eq_true] at ok
    rw [cost_cond, cost_cond, test ok.1.1, yes ok.1.2, no ok.2,
      map_eval f reads booleans ok.1.1, Output.map_test]

theorem Interpreter.map_drive {t : Interpreter A W} (f : V → W)
    {p : A → Bool} (reads : ∀ a, p a = true → t.read a = (s.read a).map f)
    (booleans : t.boolean = f ∘ s.boolean) (ok : e.all p = true) (n : Nat) :
    drive t n (.visit e []) = (drive s n (.visit e [])).map (Output.map f) := by
  have count := map_cost f reads booleans ok
  cases run : drive s n (.visit e []) with
  | none =>
    apply drive_none_iff.mpr
    rw [count]
    exact drive_none_iff.mp run
  | some out =>
    obtain ⟨enough, eq⟩ := drive_cost_iff.mp run
    apply drive_cost_iff.mpr
    rw [count, map_eval f reads booleans ok, eq]
    exact ⟨enough, rfl⟩

end JsProof.Values
