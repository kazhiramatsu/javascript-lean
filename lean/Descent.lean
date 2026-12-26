import DescentMachine

/-!
Total correctness and exact cost of a family of BigInt recurrences.

The conditional compares the parameter to a base. At the base the result
is a fixed seed. Otherwise the function evaluates the parameter, calls
itself with a positive stride subtracted, then combines the two results.
The base need not be zero, and the stride need not be one.

The family has an exact domain of termination. In particular, an initial
value above the base can still miss the base when the stride exceeds one.
-/

set_option backward.match.sparseCases false

namespace JsProof.Descent

structure Scheme where
  base : Int
  seed : Int
  op : Op
  stride : Nat
  positive : 0 < stride
  deriving Repr

/-- One comparison and the base case cost eight transitions. A recursive
    level has seventeen transitions before the call and one on return. -/
def cost (depth : Nat) := 18 * depth + 8

theorem cost_succ (k : Nat) : cost (k+1) = 17 + (cost k + 1) := by
  rw [cost, cost, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 17,
    Nat.add_assoc (18*k + 8), Nat.add_assoc (18*k) 8]

namespace Scheme

def body (r : Scheme) : Expr :=
  .condition (.binary .strictEqual .argument (.literal r.base)) (.literal r.seed)
    (.binary (.arithmetic r.op) .argument
      (.recursive (.binary (.arithmetic .sub) .argument (.literal r.stride))))

def input (r : Scheme) (k : Nat) : Int := r.base + ↑(r.stride * k)

def Reaches (r : Scheme) (x : Int) : Prop := ∃ k, x = r.input k

def depth (r : Scheme) (x : Int) := (x - r.base).toNat / r.stride

def fold (r : Scheme) : Nat → Int
  | 0 => r.seed
  | k+1 => r.op.apply (r.input (k+1)) (r.fold k)

theorem input_zero (r : Scheme) : r.input 0 = r.base := by
  rw [input, Nat.mul_zero]
  exact Int.add_zero _

theorem input_succ (r : Scheme) (k : Nat) : r.input (k+1) = r.input k + r.stride := by
  rw [input, input, Nat.mul_succ, Int.natCast_add, Int.add_assoc]

theorem input_ge (r : Scheme) (k : Nat) : r.base ≤ r.input k :=
  Int.le_add_of_nonneg_right (Int.natCast_nonneg _)

theorem input_gt (r : Scheme) (k : Nat) : r.base < r.input (k+1) := by
  rw [input_succ]
  exact Int.lt_of_le_of_lt (r.input_ge k)
    (Int.lt_add_of_pos_right _ (Int.natCast_pos.mpr r.positive))

theorem depth_input (r : Scheme) (k : Nat) : r.depth (r.input k) = k := by
  rw [depth, input, Int.add_comm, Int.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ r.positive

theorem reaches_iff (r : Scheme) (x : Int) :
    r.Reaches x ↔ x = r.input (r.depth x) := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [depth_input]
  · intro h; exact ⟨_, h⟩

/-- On every non-base input in the domain the rank strictly decreases.
    The recursive call stays in the same termination domain. -/
theorem decreases {r : Scheme} {x : Int} (h : r.Reaches x) (ne : x ≠ r.base) :
    r.Reaches (x - r.stride) ∧ r.depth (x - r.stride) < r.depth x := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => exact False.elim (ne r.input_zero)
  | succ k =>
    rw [depth_input, input_succ, Int.add_sub_cancel, depth_input]
    exact ⟨⟨k, rfl⟩, Nat.lt_succ_self _⟩

/-- Exact base execution, with no assumption about the continuation. -/
theorem base_steps (r : Scheme) (k : Stack) :
    Steps r.body 8 (.eval r.base r.body k) (.resume (.big r.seed) k) :=
  .next .condition <| .next .binary <| .next .argument <| .next .right <|
  .next .literal <| .next (.apply .same) <| .next .yes <| .next .literal .refl

/-- The outer left operand survives the recursive call, including when the
    operation is subtraction and argument order is observable. -/
theorem enter_steps (r : Scheme) (x : Int) (k : Stack) (ne : x ≠ r.base) :
    Steps r.body 17 (.eval x r.body k)
      (.eval (x - r.stride) r.body (.right (.arithmetic r.op) (.big x) :: k)) :=
  .next .condition <| .next .binary <| .next .argument <| .next .right <|
  .next .literal <| .next (.apply (.different ne)) <| .next .no <|
  .next .binary <| .next .argument <| .next .right <| .next .recursive <|
  .next .binary <| .next .argument <| .next .right <| .next .literal <|
  .next (.apply .sub) <| .next .enter .refl

theorem return_steps (r : Scheme) (x v : Int) (k : Stack) :
    Steps r.body 1 (.resume (.big v) (.right (.arithmetic r.op) (.big x) :: k))
      (.resume (.big (r.op.apply x v)) k) :=
  .next (.apply (Arithmetic.result r.op x v)) .refl

/-- Induction on the natural number of remaining strict decreases.
    The induction hypothesis is uniform in the entire suspended stack. -/
theorem execution (r : Scheme) (n : Nat) (k : Stack) :
    Steps r.body (cost n) (.eval (r.input n) r.body k) (.resume (.big (r.fold n)) k) := by
  induction n generalizing k with
  | zero =>
    rw [input_zero]
    exact r.base_steps k
  | succ n ih =>
    rw [cost_succ, fold]
    have first := r.enter_steps (r.input (n+1)) k (Int.ne_of_gt (r.input_gt n))
    have smaller : r.input (n+1) - r.stride = r.input n := by
      rw [input_succ, Int.add_sub_cancel]
    rw [smaller] at first
    exact first.chain ((ih _).chain (r.return_steps _ _ k))

theorem exact_steps (r : Scheme) (k : Nat) :
    Exec r.body (r.input k) (r.fold k) (cost k) :=
  r.execution k []

theorem reaches_exec {r : Scheme} {x : Int} (h : r.Reaches x) :
    Exec r.body x (r.fold (r.depth x)) (cost (r.depth x)) := by
  obtain ⟨k, rfl⟩ := h
  rw [depth_input]
  exact r.exact_steps k

private theorem miss_next {r : Scheme} {x : Int} (miss : ¬r.Reaches x) :
    ¬ r.Reaches (x - r.stride) := by
  rintro ⟨k, eq⟩
  apply miss
  refine ⟨k+1, ?_⟩
  rw [input_succ, ← eq, Int.sub_add_cancel]

private theorem miss_prefix {r : Scheme} (n : Nat) {x : Int} (k : Stack)
    (miss : ¬ r.Reaches x) : ∃ t, Steps r.body (17*n) (.eval x r.body k) t := by
  induction n generalizing x k with
  | zero => exact ⟨_, .refl⟩
  | succ n ih =>
    have ne : x ≠ r.base := fun eq => miss ⟨0, eq.trans r.input_zero.symm⟩
    obtain ⟨t, rest⟩ := ih (.right (.arithmetic r.op) (.big x) :: k) (miss_next miss)
    rw [Nat.mul_succ, Nat.add_comm]
    exact ⟨t, (r.enter_steps x k ne).chain rest⟩

theorem diverges {r : Scheme} {x : Int} (miss : ¬ r.Reaches x) :
    Diverges r.body (start r.body x) := by
  intro n
  obtain ⟨_, path⟩ := miss_prefix n [] miss
  exact path.prefix (Nat.le_mul_of_pos_left n (by decide : 0 < 17))

theorem below_base {r : Scheme} {x : Int} (lt : x < r.base) :
    Diverges r.body (start r.body x) := by
  apply diverges
  rintro ⟨k, rfl⟩
  exact Int.not_lt_of_ge (r.input_ge k) lt

theorem diverges_iff (r : Scheme) (x : Int) :
    Diverges r.body (start r.body x) ↔ ¬ r.Reaches x := by
  constructor
  · intro h reaches
    exact h.no_result _ _ (reaches_exec reaches)
  · exact diverges

/-- Completeness as well as soundness, for arbitrary input, output and
    proposed cost. An unreachable base cannot yield a terminating trace. -/
theorem exec_iff (r : Scheme) (x v : Int) (steps : Nat) :
    Exec r.body x v steps ↔
      x = r.input (r.depth x) ∧ v = r.fold (r.depth x) ∧ steps = cost (r.depth x) := by
  constructor
  · intro h
    by_cases eq : x = r.input (r.depth x)
    · obtain ⟨time, value⟩ := Steps.unique h (reaches_exec ((r.reaches_iff x).mpr eq))
      exact ⟨eq, Value.big.inj value, time⟩
    · exact False.elim ((diverges (fun hit => eq ((r.reaches_iff x).mp hit))).no_result _ _ h)
  · rintro ⟨eq, rfl, rfl⟩
    exact reaches_exec ((r.reaches_iff x).mpr eq)

/-- The explicit-fuel machine has no stuck states on this family. This
    is an exact threshold for each input, including misses of the base. -/
theorem run_exact (r : Scheme) (x : Int) (fuel : Nat) :
    run r.body fuel (start r.body x) =
      if x = r.input (r.depth x) then
        if cost (r.depth x) ≤ fuel then .done (.big (r.fold (r.depth x))) else .exhausted
      else .exhausted := by
  split
  · rename_i eq
    exact Steps.budget (reaches_exec ((r.reaches_iff x).mpr eq)) fuel
  · rename_i ne
    exact (diverges (fun hit => ne ((r.reaches_iff x).mp hit))).exhausted fuel

end Scheme

/-- A proof obligation covers a normal return for every input satisfying
    the precondition. Divergence on an allowed input violates totality. -/
def Total (body : Expr) (pre : Int → Prop) (post : Int → Int → Prop) : Prop :=
  ∀ x, pre x → ∃ value steps, Exec body x value steps ∧ post x value

structure Counterexample (body : Expr) (pre : Int → Prop) (post : Int → Int → Prop)
    (x actual : Int) (steps : Nat) : Prop where
  admitted : pre x
  observed : Exec body x actual steps
  violated : ¬ post x actual

theorem Counterexample.refutes {body pre post x actual steps}
    (h : Counterexample body pre post x actual steps) : ¬ Total body pre post := by
  intro success
  obtain ⟨v, _, path, valid⟩ := success _ h.admitted
  have same := Value.big.inj (Steps.unique h.observed path).2
  exact h.violated (same.symm ▸ valid)

theorem Diverges.refutes {body : Expr} {pre : Int → Prop} {post : Int → Int → Prop}
    {x : Int} (h : Diverges body (start body x)) (admitted : pre x) :
    ¬ Total body pre post := by
  intro success
  obtain ⟨_, _, path, _⟩ := success _ admitted
  exact h.no_result _ _ path

namespace Scheme

/-- Well-founded induction on the BigInt arguments of this recurrence,
    using the natural depth as the rank. Eliminate accessibility directly
    in Prop, avoiding a classical choice of a general fixpoint. -/
theorem induction_on (r : Scheme) (P : Int → Prop) (base : P r.base)
    (step : ∀ x, r.Reaches x → x ≠ r.base → P (x - r.stride) → P x)
    (x : Int) (hit : r.Reaches x) : P x := by
  have acc := (measure r.depth).wf.apply x
  induction acc with
  | intro x _ ih =>
    by_cases eq : x = r.base
    · exact eq.symm ▸ base
    · have smaller := decreases hit eq
      exact step x hit eq (ih _ smaller.2 smaller.1)

theorem fold_step {r : Scheme} {x : Int} (h : r.Reaches x) (ne : x ≠ r.base) :
    r.fold (r.depth x) = r.op.apply x (r.fold (r.depth (x - r.stride))) := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => exact False.elim (ne r.input_zero)
  | succ k =>
    have smaller : r.input (k+1) - r.stride = r.input k := by
      rw [input_succ, Int.add_sub_cancel]
    rw [smaller, depth_input, depth_input, fold]

/-- A caller proves a base obligation and preservation by one recursive
    return. Both obligations refer solely to the mathematical postcondition. -/
theorem certify (r : Scheme) (post : Int → Int → Prop) (base : post r.base r.seed)
    (step : ∀ x, r.Reaches x → x ≠ r.base → ∀ v, post (x - r.stride) v →
      post x (r.op.apply x v)) : Total r.body r.Reaches post := by
  intro x hit
  refine ⟨_, _, reaches_exec hit, ?_⟩
  refine r.induction_on (fun x => post x (r.fold (r.depth x))) ?_ ?_ x hit
  · have zero : r.depth r.base = 0 := by rw [← r.input_zero, depth_input]
    rw [zero]
    exact base
  · intro n reaches ne ih
    rw [fold_step reaches ne]
    exact step _ reaches ne _ ih

theorem total_iff (r : Scheme) (pre : Int → Prop) (post : Int → Int → Prop) :
    Total r.body pre post ↔
    ∀ x, pre x → r.Reaches x ∧ post x (r.fold (r.depth x)) := by
  constructor
  · intro total x admitted
    obtain ⟨v, t, path, ok⟩ := total x admitted
    obtain ⟨hit, eq, _⟩ := (r.exec_iff x v t).mp path
    exact ⟨(r.reaches_iff x).mpr hit, eq ▸ ok⟩
  · intro valid x admitted
    obtain ⟨hit, ok⟩ := valid x admitted
    exact ⟨_, _, reaches_exec hit, ok⟩

end Scheme

end JsProof.Descent
