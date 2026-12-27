import Test262ArgumentEscapeIndex

/-! ForBodyEvaluation on a bounded counter. A failed test exits without
another invocation. A failed assertion has no successor. Each step reads a
fresh activation. Only a primitive escapes the body, so no object identity
or mutation can be observed by a later iteration. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentEscape
open Objects DescriptorScripts

open Values

def checked (xs : List V) (i : Nat) : Bool :=
  match Arguments.atIndex xs i with
  | none => false
  | some x => strictEq x (num (i+1))

def count (xs : List V) (stop : Nat) : Nat → Nat → Bool
  | i,0 => decide (stop ≤ i)
  | i,n+1 => decide (i < stop) && checked xs i && count xs stop (i+1) n

def Loop.run (p : Loop) : Bool :=
  decide (p.start < p.stop) && decide (p.stop ≤ (values p.actuals).length) &&
    decide ((values p.actuals).length ≤ Arrays.maxLength) &&
    count (values p.actuals) p.stop p.start (p.stop-p.start)

def ReadAt (strict : Bool) (xs : List V) (i : Nat) : Prop :=
  ∃ x, Arguments.atIndex xs i = some x ∧ strictEq x (num (i+1)) = true ∧
    ArgumentProbes.read (ArgumentProbes.activation strict xs) ArgumentProbes.arg (Assign.indexKey i)
      = some (.normal x,ArgumentProbes.activation strict xs)

inductive Iterates (strict : Bool) (xs : List V) (stop : Nat) : Nat → Nat → Prop where
  | done {i} : stop ≤ i → Iterates strict xs stop i 0
  | step {i n} : i < stop → ReadAt strict xs i → Iterates strict xs stop (i+1) n →
      Iterates strict xs stop i (n+1)

variable {strict : Bool} {xs : List V} {i n stop : Nat}

theorem checked_iff (small : xs.length ≤ Arrays.maxLength) (idx : i < Arrays.maxLength) :
    checked xs i = true ↔ ReadAt strict xs i := by
  constructor
  · intro ok
    unfold checked at ok
    cases hit : Arguments.atIndex xs i with
    | none => rw [hit] at ok; cases ok
    | some x =>
      rw [hit] at ok
      exact ⟨_,hit,ok,read_index small idx hit strict⟩
  · rintro ⟨x,hit,eq,_⟩
    rw [checked,hit]
    exact eq

theorem count_iff (bound : stop ≤ xs.length) (small : xs.length ≤ Arrays.maxLength) :
    count xs stop i n = true ↔ Iterates strict xs stop i n := by
  induction n generalizing i with
  | zero =>
    rw [count,decide_eq_true_eq]
    constructor
    · exact Iterates.done
    · intro steps; cases steps with | done h => exact h
  | succ n ih =>
    rw [count,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨lt,hit⟩,tail⟩
      exact .step lt ((checked_iff small (Nat.lt_of_lt_of_le lt (Nat.le_trans bound small))).mp hit)
        (ih.mp tail)
    · intro steps
      cases steps with
      | step lt hit tail =>
        exact ⟨⟨lt,(checked_iff small (Nat.lt_of_lt_of_le lt (Nat.le_trans bound small))).mpr hit⟩,
          ih.mpr tail⟩

def Loop.Passes (p : Loop) (strict : Bool) : Prop :=
  p.start < p.stop ∧ p.stop ≤ (values p.actuals).length ∧
    (values p.actuals).length ≤ Arrays.maxLength ∧
    Iterates strict (values p.actuals) p.stop p.start (p.stop-p.start)

theorem Loop.run_iff {p : Loop} : p.run = true ↔ p.Passes strict := by
  simp only [run,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨lt,bound⟩,small⟩,ok⟩
    exact ⟨lt,bound,small,(count_iff bound small).mp ok⟩
  · rintro ⟨lt,bound,small,steps⟩
    exact ⟨⟨⟨lt,bound⟩,small⟩,(count_iff bound small).mpr steps⟩

theorem Iterates.every (steps : Iterates strict xs stop i n) (k : Nat) (lt : k < n) :
    i+k < stop ∧ ReadAt strict xs (i+k) := by
  induction steps generalizing k with
  | done => exact False.elim (Nat.not_lt_zero _ lt)
  | @step i n checked read _ ih =>
    cases k with
    | zero => exact ⟨checked,read⟩
    | succ k =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih k (Nat.lt_of_succ_lt_succ lt)

theorem Iterates.exits (steps : Iterates strict xs stop i n) (lo : i ≤ stop) :
    i + n = stop := by
  induction steps with
  | done ge => exact Nat.le_antisymm lo ge
  | step lt _ _ ih =>
    rw [Nat.add_succ,← Nat.succ_add]
    exact ih lt

end JsProof.Test262.ArgumentEscape
