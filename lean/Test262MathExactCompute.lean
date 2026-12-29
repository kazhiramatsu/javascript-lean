import Test262MathExactArguments

/-! Exact calls on a pristine Math intrinsic. The logarithm, log10
and log2 share precisely the implemented domain. The full finite-input
approximation of transcendental functions is outside this fragment. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.MathExact
open Values
open Objects.DataViews (SmallFloat)
open Compound.ArithmeticNumber (unsigned)

inductive Method where
  | special (op : MathSpecial.Op)
  | integral (mode : MathIntegral.Mode)
  | extreme (greatest : Bool)
  | hypot | atan2 | fround (fmt : SmallFloat) | clz32 | imul
  deriving Repr, Lean.ToExpr

def first (xs : List Number) := xs.headD Number.nan
def second (xs : List Number) := first xs.tail

def angle (y x : Number) : Option Number :=
  if y.isNaN || x.isNaN then some .nan
  else if y.isZero && (x.gt .posZero || x.sameValue .posZero) then some y
  else if y.isFinite && x.sameValue .posInfinity then
    some (MathSpecial.signed (ObjectBox.sign y) .posZero)
  else none

inductive Angle (y x : Number) : Number → Prop where
  | undefined (invalid : y.isNaN || x.isNaN) : Angle y x .nan
  | zero (valid : (y.isNaN || x.isNaN) = false)
      (preserve : y.isZero && (x.gt .posZero || x.sameValue .posZero)) : Angle y x y
  | limit (finite : y.isFinite = true) (unbounded : x = .posInfinity) :
      Angle y x (MathSpecial.signed (ObjectBox.sign y) .posZero)

theorem angle_rule {y x out} (ok : angle y x = some out) : Angle y x out := by
  unfold angle at ok
  cases invalid : y.isNaN || x.isNaN with
  | true => rw [invalid] at ok; cases ok; exact .undefined invalid
  | false =>
    rw [invalid] at ok
    cases keep : y.isZero && (x.gt .posZero || x.sameValue .posZero) with
    | true => rw [keep] at ok; cases ok; exact .zero invalid keep
    | false =>
      rw [keep] at ok
      cases last : y.isFinite && x.sameValue .posInfinity with
      | false => rw [last] at ok; cases ok
      | true =>
        rw [last] at ok
        cases ok
        obtain ⟨finite,inf⟩ := Bool.and_eq_true_iff.mp last
        exact .limit finite ((Number.sameValue_iff _ _).mp inf)

def compute (xs : List Number) : Method → Option Number
  | .special op => MathSpecial.eval op (first xs)
  | .integral mode => some (MathIntegral.eval mode (first xs))
  | .extreme g => some (extreme g (seed g) xs)
  | .hypot => hypotenuse xs
  | .atan2 => angle (first xs) (second xs)
  | .fround fmt => some (compress fmt (first xs))
  | .clz32 => some (.ofNat (highZeros (unsigned (first xs))))
  | .imul => some (imul (first xs) (second xs))

inductive Computes (xs : List Number) : Method → Number → Prop where
  | special (exact : MathSpecial.Spec op (first xs) y) : Computes xs (.special op) y
  | integral (rounded : MathIntegral.Rounded m (first xs) y) : Computes xs (.integral m) y
  | extreme (trace : Extreme g (seed g) xs y) : Computes xs (.extreme g) y
  | hypot (answer : Hypot xs y) : Computes xs .hypot y
  | atan2 (branch : Angle (first xs) (second xs) y) : Computes xs .atan2 y
  | fround (rounded : Narrowed fmt (first xs) y) : Computes xs (.fround fmt) y
  | clz32 (range : unsigned (first xs) < 2^32)
      (width : unsigned (first xs) ≠ 0 → n + (unsigned (first xs)).log2 + 1 = 32)
      (empty : unsigned (first xs) = 0 → n = 32) : Computes xs .clz32 (.ofNat n)
  | imul (a : unsigned (first xs) < 2^32) (b : unsigned (second xs) < 2^32) :
      Computes xs .imul (MathExact.imul (first xs) (second xs))

theorem computed {xs m y} (ok : compute xs m = some y) : Computes xs m y := by
  cases m with
  | special => exact .special (MathSpecial.valid ok)
  | integral mode => exact .integral ((MathIntegral.eval_iff _ _ _).mp (Option.some.inj ok))
  | extreme => cases ok; exact .extreme (extreme_rule _ _ _)
  | hypot => exact .hypot (hypot_rule ok)
  | atan2 => exact .atan2 (angle_rule ok)
  | fround => cases ok; exact .fround (narrowed _ _)
  | clz32 =>
    cases ok
    exact .clz32 (wordBound _) (leading_zero_count _) (by intro eq; rw [highZeros,eq]; rfl)
  | imul => cases ok; exact .imul (wordBound _) (wordBound _)

end JsProof.Test262.MathExact
