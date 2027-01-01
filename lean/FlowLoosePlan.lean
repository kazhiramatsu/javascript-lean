import FlowCoercionOrder

/-!
Plan for non-strict equality in the module reader. The route depends
only on the two evaluated values. A nullish comparison skips all hooks,
even for a revoked proxy. A mixed comparison can invoke ToPrimitive
only on the selected side, using the default hint.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Loose
open SourceConversion
open Objects.Conversion (IsPrimitive)
variable {m : Module} {invert : Bool} {x y : Val}

inductive Route where
  | known (equal : Bool)
  | left (id : Nat) (rhs : Val)
  | right (lhs : Val) (id : Nat)
  | finish (lhs rhs : Val)

def route : Val → Val → Route
  | .object i,.object j => .known (decide (i = j))
  | .object _,.primitive .null | .object _,.primitive .undef
  | .primitive .null,.object _ | .primitive .undef,.object _ => .known false
  | .object i,v => .left i v
  | v,.object i => .right v i
  | a,b => .finish a b

def finish (invert : Bool) (x y : Val) : Action Val :=
  Act.lift "binary conversion" (result invert x y)

def plan (m : Module) (invert : Bool) : Route → Action Val
  | .known b => Act.pure (flag (b != invert))
  | .left i y => Act.bind (primitive m none (.object i)) fun v => finish invert v y
  | .right x j => Act.bind (primitive m none (.object j)) fun v => finish invert x v
  | .finish x y => finish invert x y

theorem left_plan (m : Module) (invert : Bool) (i : Nat)
    (simple : IsPrimitive y) (present : nullish y = false) :
    binaryOp m (.loose invert) (.object i) y = plan m invert (.left i y) := by
  have miss : immediate (.object i) y = none := by
    cases y with
    | object => contradiction
    | primitive d => cases d <;> first | rfl | contradiction
    | symbol => rfl
  have pure : primitive m none y = Act.pure y := by
    cases y <;> first | rfl | contradiction
  rw [binary_plan (by rw [primitiveBinary,result,miss]; rfl),ordered,plan,operands,pure]
  rfl

theorem right_plan (m : Module) (invert : Bool) (i : Nat)
    (simple : IsPrimitive x) (present : nullish x = false) :
    binaryOp m (.loose invert) x (.object i) = plan m invert (.right x i) := by
  have miss : immediate x (.object i) = none := by
    cases x with
    | object => contradiction
    | primitive d => cases d <;> first | rfl | contradiction
    | symbol => rfl
  have pure : primitive m none x = Act.pure x := by
    cases x <;> first | rfl | contradiction
  rw [binary_plan (by rw [primitiveBinary,result,miss]; rfl),ordered,plan,operands,pure]
  change Act.bind (primitive m none (.object i)) _ = _
  rfl

theorem both_plan (m : Module) (invert : Bool) (a : IsPrimitive x) (b : IsPrimitive y) :
    binaryOp m (.loose invert) x y = finish invert x y := by
  have plain (v : Val) (h : IsPrimitive v) : primitive m none v = Act.pure v := by
    cases v <;> first | rfl | contradiction
  rw [binaryOp,operands,plain _ a,plain _ b,finish]
  dsimp only [Act.bind,Act.pure,Plan.bind]
  rw [primitiveBinary]
  cases result invert x y <;> rfl

theorem schedule (m : Module) (invert : Bool) (x y : Val) :
    binaryOp m (.loose invert) x y = plan m invert (route x y) := by
  cases x with
  | object i =>
    cases y with
    | object => rfl
    | symbol => exact left_plan m invert i trivial rfl
    | primitive d => cases d <;> first | rfl | exact left_plan m invert i trivial rfl
  | primitive d =>
    cases y with
    | object j => cases d <;> first | rfl | exact right_plan m invert j trivial rfl
    | _ => cases d <;> exact both_plan m invert trivial trivial
  | symbol =>
    cases y with
    | object j => exact right_plan m invert j trivial rfl
    | _ => exact both_plan m invert trivial trivial

end JsProof.Flow.Loose
