import NumberOrder
import ValueDomain
import ValueMachine

/- Concrete evaluation and its finite control abstraction. The symbolic
   result may retain the entire argument or one of its projections. No
   string or BigInt value is truncated by the abstraction. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

def Atom.supported : Atom → Bool
  | .lit v => v.value.wellFormed
  | .unit _ i | .longer i => decide (i < 8)
  | _ => true

-- An absent own property requires ordinary lookup on the prototype. A
-- read on null or undefined instead throws, unless the chain is optional.
def absent (nullish optional : Bool) (key : Property) : Output Datum :=
  if nullish then (if optional then Datum.undef.out else .typeError) else .prototype key

def Datum.read (x : Datum) : Atom → Output Datum
  | .input => x.out
  | .lit v => v.value.out
  | .test t => (flag (x.test t)).out
  | .length optional => match x with
    | .text s => (number (Number.ofNat s.length)).out
    | other => absent other.nullish optional .length
  | .unit optional i => match x with
    | .text s => match Text.atUnit s i with
      | some u => (text u).out
      | none => .prototype (.index i)
    | other => absent other.nullish optional (.index i)
  | .longer i => match x with
    | .text s => (flag ((Number.ofNat s.length).gt (Number.ofNat i))).out
    | other => absent other.nullish false .length

def concrete (x : Datum) : Interpreter Atom Datum := ⟨x.read, Datum.flag⟩

inductive Projection where
  | arg
  | fixed (v : Datum)
  | unit (i : Nat)
  | length
  deriving Repr, DecidableEq, Lean.ToExpr

-- The total projections used by specifications return undefined for a
-- missing unit. JavaScript execution must independently prove the read safe.
def Projection.apply (x : Datum) : Projection → Datum
  | .arg => x
  | .fixed v => v
  | .unit i => match x with
    | .text s => match Text.atUnit s i with
      | some u => .text u
      | none => .undef
    | _ => .undef
  | .length => match x with
    | .text s => .number (Number.ofNat s.length)
    | _ => .undef

def fixed (v : Datum) := v.out.map Projection.fixed

def Shape.read (s : Shape) : Atom → Output Projection
  | .input => .ret .arg s.truth s.nullish
  | .lit v => fixed v.value
  | .test t => fixed (.flag (s.test t))
  | .length optional => match s with
    | .text n => .ret .length (decide (0 < n)) false
    | other => (absent other.nullish optional .length).map .fixed
  | .unit optional i => match s with
    | .text n => if i < n then .ret (.unit i) true false else .prototype (.index i)
    | other => (absent other.nullish optional (.index i)).map .fixed
  | .longer i => match s with
    | .text n => fixed (.flag (decide (i < n)))
    | other => (absent other.nullish false .length).map .fixed

def symbolic (s : Shape) : Interpreter Atom Projection :=
  ⟨s.read, fun b => .fixed (.flag b)⟩

theorem fixed_apply (x : Datum) (o : Output Datum) :
    (o.map .fixed).map (Projection.apply x) = o := by cases o <;> rfl

theorem width_test {i : Nat} (hi : i < 8) (n : Nat) :
    decide (i < n) = decide (i < width n) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, width_lt hi]

private theorem text_length (s : Text) (opt : Bool) :
    (Datum.text s).read (.length opt) =
    (((Datum.text s).shape).read (.length opt)).map (Projection.apply (.text s)) := by
  simp only [Datum.read, Datum.out, Datum.truth, Number.natural_truth, Datum.nullish, Datum.shape,
    Shape.read, Output.map, Projection.apply, ← width_test (by decide : 0 < 8)]

private theorem text_unit (s : Text) (opt : Bool) {i : Nat} (hi : i < 8) :
    (Datum.text s).read (.unit opt i) =
    (((Datum.text s).shape).read (.unit opt i)).map (Projection.apply (.text s)) := by
  simp only [Datum.read, Datum.shape, Shape.read]
  cases Nat.lt_or_ge i s.length with
  | inl h =>
    rw [Text.atUnit_get h, ite_eq_left ((width_lt hi _).mpr h), Output.map, Projection.apply,
        Text.atUnit_get h]
    rfl
  | inr h =>
    have miss : ¬i < width s.length := fun hi' => Nat.not_lt_of_ge h ((width_lt hi _).mp hi')
    rw [Text.atUnit_none.mpr h, ite_eq_right miss]
    rfl

theorem read_exact (x : Datum) (a : Atom) (ok : a.supported = true) :
    x.read a = (x.shape.read a).map (Projection.apply x) := by
  cases a with
  | input =>
    rw [Datum.read, Datum.out, shape_truth, shape_nullish]
    rfl
  | lit => rfl
  | test t =>
    rw [Datum.read, shape_test]
    rfl
  | length opt =>
    cases x with
    | text s => exact text_length s opt
    | number n =>
      simp only [Datum.shape, Number.shape]
      split <;> first | rfl | split <;> rfl
    | _ => cases opt <;> rfl
  | unit opt i =>
    cases x with
    | text s => exact text_unit s opt (of_decide_eq_true ok)
    | number n =>
      simp only [Datum.shape, Number.shape]
      split <;> first | rfl | split <;> rfl
    | _ => cases opt <;> rfl
  | longer i =>
    cases x with
    | text s =>
      have small : i < 8 := of_decide_eq_true ok
      have numeric := Number.natural_gt_bound s.length (Nat.lt_trans small (by decide : 8 < 2^53))
      have test : (Number.ofNat s.length).gt (Number.ofNat i) =
          decide (i < width s.length) := numeric.trans (width_test small _)
      rw [Datum.read, test]
      rfl
    | number n =>
      simp only [Datum.shape, Number.shape]
      split <;> first | rfl | split <;> rfl
    | _ => rfl

theorem eval_exact (x : Datum) {e : Tree Atom} (ok : e.all Atom.supported = true) :
    (concrete x).eval e = ((symbolic x.shape).eval e).map (Projection.apply x) :=
  Interpreter.map_eval (Projection.apply x) (s := symbolic x.shape) (t := concrete x)
    (read_exact x) rfl ok

theorem exec_exact (x : Datum) {e : Tree Atom} (ok : e.all Atom.supported = true)
    (o : Output Datum) :
    Exec (concrete x) e o ↔ ((symbolic x.shape).eval e).map (Projection.apply x) = o := by
  rw [exec_iff, eval_exact x ok]

theorem isolated_exact (x : Datum) {e : Tree Atom} (ok : e.all Atom.supported = true) :
    ((concrete x).eval e).isolated = ((symbolic x.shape).eval e).isolated := by
  rw [eval_exact x ok, Output.map_isolated]

end JsProof.Values
