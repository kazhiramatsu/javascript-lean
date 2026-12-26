import Descent

/-!
An exact decision procedure for quadratic postconditions over the entire
termination domain of an additive scheme. The two sides of the proposed
equality have constant second differences in the recursion depth. The
proof below derives equality at every depth from three consecutive values.
No evaluation bound is used to justify a positive result.
-/

set_option backward.match.sparseCases false

namespace JsProof.Descent

/-- The property is an exact integer equality. A zero scale is allowed
    and simply makes the equality independent of the returned value. -/
structure Quadratic where
  square : Int
  linear : Int
  constant : Int
  scale : Int
  deriving Repr

namespace Quadratic

def polynomial (q : Quadratic) (x : Int) :=
  q.square * (x*x) + q.linear * x + q.constant

def post (q : Quadratic) (x value : Int) : Prop :=
  q.polynomial x = q.scale * value

def Agrees (q : Quadratic) (r : Scheme) (k : Nat) : Prop :=
  q.post (r.input k) (r.fold k)

instance (q : Quadratic) (r : Scheme) (k : Nat) : Decidable (q.Agrees r k) :=
  inferInstanceAs (Decidable (q.polynomial (r.input k) = q.scale * r.fold k))

private def termDelta (q : Quadratic) (d x : Int) :=
  q.square * (x*d + d*x + d*d) + q.linear * d

private def resultDelta (q : Quadratic) (d x : Int) := q.scale * (x+d)

private def termAccel (q : Quadratic) (d : Int) := q.square * (d*d + d*d)

private def resultAccel (q : Quadratic) (d : Int) := q.scale * d

private theorem exchange (a b c d : Int) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [Int.add_assoc, Int.add_left_comm b c, Int.add_assoc a c]

private theorem square_add (x d : Int) :
    (x+d)*(x+d) = x*x + (x*d + d*x + d*d) := by
  rw [Int.add_mul, Int.mul_add x, Int.mul_add d, Int.add_assoc (x*x), Int.add_assoc (x*d)]

private theorem polynomial_add (q : Quadratic) (d x : Int) :
    q.polynomial (x+d) = q.polynomial x + q.termDelta d x := by
  unfold polynomial termDelta
  rw [square_add, Int.mul_add q.square, Int.mul_add q.linear, exchange,
    Int.add_right_comm (q.square * (x*x) + _) _ q.constant]

private theorem result_add {r : Scheme} (op : r.op = .add) (q : Quadratic) (k : Nat) :
    q.scale * r.fold (k+1) = q.scale * r.fold k + q.resultDelta r.stride (r.input k) := by
  rw [Scheme.fold, Scheme.input_succ, op, Op.apply, Int.mul_add, Int.add_comm]
  rfl

private theorem next_term_delta (q : Quadratic) (d x : Int) :
    q.termDelta d (x+d) = q.termDelta d x + q.termAccel d := by
  unfold termDelta termAccel
  rw [Int.add_mul x d d, Int.mul_add d x d, exchange,
    Int.add_right_comm (x*d+d*x) (d*d+d*d) (d*d), Int.mul_add q.square,
    Int.add_right_comm _ _ (q.linear * d)]

private theorem next_result_delta (q : Quadratic) (d x : Int) :
    q.resultDelta d (x+d) = q.resultDelta d x + q.resultAccel d := by
  exact Int.mul_add q.scale (x+d) d

private def EqualDelta (q : Quadratic) (r : Scheme) (k : Nat) : Prop :=
  q.termDelta r.stride (r.input k) = q.resultDelta r.stride (r.input k)

private theorem successor {q : Quadratic} {r : Scheme} {k : Nat}
    (op : r.op = .add) (equal : q.Agrees r k) :
    q.Agrees r (k+1) ↔ q.EqualDelta r k := by
  unfold Agrees post at equal ⊢
  rw [Scheme.input_succ, polynomial_add, result_add op, equal, Int.add_right_inj]
  rfl

private theorem slope {q : Quadratic} {r : Scheme} {k : Nat}
    (equal : q.EqualDelta r k) :
    q.EqualDelta r (k+1) ↔ q.termAccel r.stride = q.resultAccel r.stride := by
  unfold EqualDelta at equal ⊢
  rw [Scheme.input_succ, next_term_delta, next_result_delta, equal, Int.add_right_inj]

theorem total_iff (q : Quadratic) (r : Scheme) :
    Total r.body r.Reaches q.post ↔ ∀ k, q.Agrees r k := by
  rw [r.total_iff]
  constructor
  · intro total k
    have result := (total (r.input k) ⟨k, rfl⟩).2
    rw [Scheme.depth_input] at result
    exact result
  · intro all x reaches
    obtain ⟨k, rfl⟩ := reaches
    rw [Scheme.depth_input]
    exact ⟨⟨k, rfl⟩, all k⟩

/-- Three consecutive depths are sufficient, including for arbitrary
    bases, initial results, positive strides and integer coefficients. -/
theorem three_iff (q : Quadratic) {r : Scheme} (op : r.op = .add) :
    Total r.body r.Reaches q.post ↔ q.Agrees r 0 ∧ q.Agrees r 1 ∧ q.Agrees r 2 := by
  rw [q.total_iff]
  constructor
  · exact fun h => ⟨h 0, h 1, h 2⟩
  · rintro ⟨zero, one, two⟩
    have delta0 := (successor op zero).mp one
    have delta1 := (successor op one).mp two
    have fixed := (slope delta0).mp delta1
    have all : ∀ k, q.EqualDelta r k := by
      intro k
      induction k with
      | zero => exact delta0
      | succ _ ih => exact (slope ih).mpr fixed
    intro k
    induction k with
    | zero => exact zero
    | succ k ih => exact (successor op ih).mpr (all k)

/-- The two numerical sides are kept separately. A failed equality need
    not specify a unique expected output when its scale is zero. -/
structure Witness where
  depth : Nat
  input : Int
  actual : Int
  steps : Nat
  lhs : Int
  rhs : Int
  deriving Repr

inductive Decision where
  | unsupported
  | proved
  | refuted (w : Witness)
  deriving Repr

def witness (q : Quadratic) (r : Scheme) (k : Nat) : Witness :=
  ⟨k, r.input k, r.fold k, cost k, q.polynomial (r.input k), q.scale * r.fold k⟩

private def firstFailure (q : Quadratic) (r : Scheme) : Option Nat :=
  if q.Agrees r 0 then
    if q.Agrees r 1 then
      if q.Agrees r 2 then none else some 2
    else some 1
  else some 0

/-- A non-additive scheme always produces an explicit unsupported result. -/
def check (q : Quadratic) (r : Scheme) : Decision :=
  match r.op with
  | .add =>
    match q.firstFailure r with
    | none => .proved
    | some k => .refuted (q.witness r k)
  | _ => .unsupported

private theorem no_failure (q : Quadratic) (r : Scheme) :
    q.firstFailure r = none ↔ q.Agrees r 0 ∧ q.Agrees r 1 ∧ q.Agrees r 2 := by
  unfold firstFailure
  split
  · rename_i a
    split
    · rename_i b
      split
      · rename_i c
        exact ⟨fun _ => ⟨a,b,c⟩, fun _ => rfl⟩
      · rename_i c
        exact ⟨fun bad => (by cases bad), fun h => False.elim (c h.2.2)⟩
    · rename_i b
      exact ⟨fun bad => (by cases bad), fun h => False.elim (b h.2.1)⟩
  · rename_i a
    exact ⟨fun bad => (by cases bad), fun h => False.elim (a h.1)⟩

private theorem failed {q : Quadratic} {r : Scheme} {k : Nat}
    (hit : q.firstFailure r = some k) :
    k ≤ 2 ∧ ¬ q.Agrees r k ∧ ∀ j < k, q.Agrees r j := by
  unfold firstFailure at hit
  split at hit
  · rename_i a
    split at hit
    · rename_i b
      split at hit <;> cases hit
      rename_i c
      refine ⟨Nat.le_refl _, c, ?_⟩
      intro j lt
      cases j with
      | zero => exact a
      | succ j =>
        have zero := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.lt_of_succ_lt_succ lt))
        subst j
        exact b
    · rename_i b
      cases hit
      refine ⟨by decide, b, ?_⟩
      intro j lt
      cases Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ lt)
      exact a
  · rename_i a
    cases hit
    exact ⟨Nat.zero_le _, a, fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩

theorem proved_iff (q : Quadratic) (r : Scheme) :
    q.check r = .proved ↔ r.op = .add ∧ Total r.body r.Reaches q.post := by
  unfold check
  cases op : r.op with
  | add =>
    rw [q.three_iff op, ← q.no_failure]
    cases eq : q.firstFailure r with
    | none => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | some k => exact ⟨fun h => (by cases h), fun h => by cases h.2⟩
  | sub | mul => exact ⟨fun h => (by cases h), fun h => by cases h.1⟩

theorem unsupported_iff (q : Quadratic) (r : Scheme) :
    q.check r = .unsupported ↔ r.op ≠ .add := by
  unfold check
  cases r.op with
  | add =>
    cases q.firstFailure r <;>
      exact ⟨fun h => (by cases h), fun h => False.elim (h rfl)⟩
  | sub | mul => exact ⟨fun _ e => (by cases e), fun _ => rfl⟩

structure Minimal (q : Quadratic) (r : Scheme) (w : Witness) : Prop where
  additive : r.op = .add
  depthBound : w.depth ≤ 2
  details : w = q.witness r w.depth
  mismatch : w.lhs ≠ w.rhs
  counterexample : Counterexample r.body r.Reaches q.post w.input w.actual w.steps
  earlier : ∀ x, r.Reaches x → x < w.input →
    ∀ y n, Exec r.body x y n → q.post x y

private theorem least {q : Quadratic} {r : Scheme} {k : Nat}
    (op : r.op = .add) (hit : q.firstFailure r = some k) :
    q.Minimal r (q.witness r k) := by
  obtain ⟨bound, wrong, prior⟩ := failed hit
  refine ⟨op, bound, rfl, wrong, ⟨⟨k, rfl⟩, r.exact_steps k, wrong⟩, ?_⟩
  intro x reaches smaller y n path
  obtain ⟨j, rfl⟩ := reaches
  have earlier : j < k := by
    apply Nat.lt_of_not_ge
    intro le
    have ordered : r.input k ≤ r.input j :=
      Int.add_le_add_left (Int.ofNat_le.mpr (Nat.mul_le_mul_left r.stride le)) r.base
    exact Int.not_lt_of_ge ordered smaller
  have same := Value.big.inj (Steps.unique path (r.exact_steps j)).2
  rw [same]
  exact prior j earlier

theorem exposes {q : Quadratic} {r : Scheme} {w : Witness}
    (obs : q.check r = .refuted w) : q.Minimal r w := by
  unfold check at obs
  cases op : r.op <;> rw [op] at obs
  · cases e : q.firstFailure r with
    | none => rw [e] at obs; cases obs
    | some k =>
      rw [e] at obs
      cases obs
      exact least op e
  · cases obs
  · cases obs

theorem refuted_iff (q : Quadratic) (r : Scheme) :
    (∃ w, q.check r = .refuted w) ↔ r.op = .add ∧ ¬ Total r.body r.Reaches q.post := by
  constructor
  · rintro ⟨w, h⟩
    have bad := exposes h
    exact ⟨bad.additive, bad.counterexample.refutes⟩
  · rintro ⟨op, invalid⟩
    cases obs : q.check r with
    | unsupported => exact False.elim (((q.unsupported_iff r).mp obs) op)
    | proved => exact False.elim (invalid ((q.proved_iff r).mp obs).2)
    | refuted w => exact ⟨w, rfl⟩

/-- A closed exact relation for every additive scheme. For stride d it is
    x² + dx + (2d·seed - base² - d·base) = 2d·result. -/
def inferred (r : Scheme) : Quadratic :=
  let d := (r.stride : Int)
  ⟨1, d, (d+d)*r.seed - (r.base*r.base + d*r.base), d+d⟩

theorem inferred_correct {r : Scheme} (op : r.op = .add) :
    Total r.body r.Reaches (inferred r).post := by
  apply ((inferred r).total_iff r).mpr
  intro k
  induction k with
  | zero =>
    unfold Agrees post polynomial
    rw [Scheme.input_zero, Scheme.fold]
    unfold inferred
    dsimp only
    rw [Int.one_mul, Int.add_comm (r.base*r.base + _), Int.sub_add_cancel]
  | succ k ih =>
    apply (successor op ih).mpr
    let x := r.input k
    let d := (r.stride : Int)
    change 1 * (x*d + d*x + d*d) + d*d = (d+d)*(x+d)
    rw [Int.one_mul, Int.mul_comm x d, Int.add_assoc (d*x + d*x),
      Int.add_mul d d, Int.mul_add d x d, exchange (d*x) (d*d) (d*x) (d*d)]

theorem inferred_proved {r : Scheme} (op : r.op = .add) :
    (inferred r).check r = .proved :=
  ((inferred r).proved_iff r).mpr ⟨op, inferred_correct op⟩

end Quadratic

end JsProof.Descent
