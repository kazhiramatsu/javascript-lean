import Test262MathApproxIdeal

/-!
Separate mandatory logarithm cases from positive finite results deferred to an approximation policy. A next-representable output demonstrates what happens if the policy changes one bit of precision in the reference result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathApprox
open JsProof.Values
open Binary64 (infinity)

inductive Argument where
  | numeric (n : Number)
  | null | undef
  deriving Repr, Lean.ToExpr

def Argument.number : Argument → Number
  | .numeric n => n
  | .null => .posZero
  | .undef => .nan

inductive Invocation where
  | log (base : Base) (argument : Argument)
  | hypot (x y : Nat)
  | power (base magnitude : Nat)
  deriving Repr, Lean.ToExpr

inductive Route where
  | fixed (answer : Number)
  | request (q : Query)

def Invocation.route : Invocation → Route
  | .log b x =>
    match MathSpecial.eval .log x.number with
    | some y => .fixed y
    | none => .request (.logarithm b x.number)
  | .hypot a b => .request (.norm a b)
  | .power b n => .request (.reciprocal b n)

def Invocation.answer (i : Invocation) (policy : Policy) : Number :=
  match i.route with
  | .fixed y => y
  | .request q => policy q

theorem log_fixed (ok : MathSpecial.eval .log x.number = some y)
    (b : Base) (policy : Policy) :
    MathSpecial.Spec .log x.number y ∧ (Invocation.log b x).answer policy = y := by
  refine ⟨MathSpecial.valid ok,?_⟩
  rw [Invocation.answer,Invocation.route,ok]

theorem log_branch (yes : (Invocation.log b x).route = .request q) :
    q = .logarithm b x.number ∧
    MathSpecial.route .log (MathSpecial.region x.number) = .approximate := by
  rw [Invocation.route,MathSpecial.eval] at yes
  cases zone : MathSpecial.region x.number with
  | nan | zero | infinite =>
    rw [zone] at yes
    first | cases yes | (rename_i s; cases s <;> cases yes)
  | inner s | unit s | outer s =>
    rw [zone] at yes
    cases s <;> first | cases yes | skip
    all_goals exact ⟨rfl,rfl⟩

def reference (q : Query) := (candidate q).getD .nan

def increment : Number → Number
  | .signed false m => .fromMagnitude false (m.val+1)
  | _ => .nan

def nearby (q : Query) := increment (reference q)

def available : Number → Bool
  | .signed false m => decide (m.val+1 < infinity)
  | _ => false

inductive Adjacent : Number → Number → Prop
  | up {i j} : j.val = i.val+1 → j.val < infinity →
     Adjacent (.signed false i) (.signed false j)

theorem adjacent (ok : available x = true) : Adjacent x (increment x) := by
  cases x with
  | nan => cases ok
  | signed sign i =>
    cases sign with
    | true => cases ok
    | false =>
      rw [available,decide_eq_true_eq] at ok
      rw [increment,Number.fromMagnitude,dite_eq_left (Nat.le_of_lt ok)]
      exact .up rfl ok

theorem Adjacent.different (moved : Adjacent x y) : x ≠ y := by
  cases moved with
  | up next _ =>
    intro eq
    cases (Number.signed.inj eq).2
    exact Nat.ne_of_lt (Nat.lt_succ_self _) next

structure Assertion where
  op : Invocation
  expected : Number
  message : Text
  deriving Repr, Lean.ToExpr

def Assertion.check (a : Assertion) :=
  match a.op.route with
  | .fixed y => y.sameValue a.expected
  | .request q =>
    match candidate q with
    | none => false
    | some x => available x && x.sameValue a.expected

def Assertion.Rationale (a : Assertion) :=
  match a.op.route with
  | .fixed y => y = a.expected
  | .request q => candidate q = some a.expected ∧ available a.expected = true

theorem Assertion.check_iff (a : Assertion) : a.check = true ↔ a.Rationale := by
  rw [check,Rationale]
  cases a.op.route with
  | fixed y => exact Number.sameValue_iff _ _
  | request q =>
    dsimp only
    cases candidate q with
    | none => exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩
    | some x =>
      change (available x && x.sameValue a.expected) = true ↔
        some x = some a.expected ∧ available a.expected = true
      rw [Bool.and_eq_true,Number.sameValue_iff,Option.some.injEq]
      exact ⟨fun ⟨ok,eq⟩ => ⟨eq,eq ▸ ok⟩,fun ⟨eq,ok⟩ => ⟨eq ▸ ok,eq⟩⟩

end JsProof.Test262.MathApprox
