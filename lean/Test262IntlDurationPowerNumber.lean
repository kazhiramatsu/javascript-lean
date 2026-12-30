import Test262IntlDurationPowerSyntax
import ObjectCompoundPower
import Test262JSONDecimal
import Test262Reflexivity

/-!
Of the five initializer expressions, only the general exponentiation step needs a host pin. The following additions and subtractions are ordinary binary64 operations. Retain every bit of Number.MAX_VALUE when converting to an integer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPower
open Values Objects


set_option exponentiation.threshold 4096
open Objects.Compound.Power (Engine ExactAt)
open NumberOps (Exact)
def maxSafe := 9007199254740991
def largest := Number.ofBits 0x7fefffffffffffff
def chosenPower (engine : Engine) := engine (.ofNat 2) (.ofNat 32)
def Expr.compute (engine : Engine) : Expr → Option Number
  | .pow => some (chosenPower engine)
  | .above => JSONDecimal.add (chosenPower engine) (.ofNat 1)
  | .below => JSONDecimal.add (chosenPower engine) (Number.ofNat 1).negate
  | .safe => some (.ofNat maxSafe)
  | .maximum => some largest

def Expr.step : Expr → Nat
  | .pow => 4294967296
  | .above => 4294967297
  | .below => 4294967295
  | .safe => maxSafe
  | .maximum => (2^53-1) * 2^971

def Expr.value : Expr → Number
  | .maximum => largest
  | x => .ofNat x.step

theorem Expr.exact (x : Expr) : Exact (.number x.value) (Int.ofNat x.step) := by
  unfold Exact
  cases x <;> kernel_rfl

theorem Expr.evaluated {e : Engine} (ok : ExactAt e 2 32) (x : Expr) :
    x.compute e = some x.value := by
  have equality : chosenPower e = Number.ofNat 4294967296 := ok
  cases x with
  | pow => exact congrArg some equality
  | safe | maximum => rfl
  | above =>
    exact (congrArg (fun v => JSONDecimal.add v (.ofNat 1)) equality).trans
      (show JSONDecimal.add (.ofNat 4294967296) (.ofNat 1) = some Expr.above.value by kernel_rfl)
  | below =>
    exact (congrArg (fun v => JSONDecimal.add v (Number.ofNat 1).negate) equality).trans
      (show JSONDecimal.add (.ofNat 4294967296) (Number.ofNat 1).negate = some Expr.below.value by kernel_rfl)

theorem adjusted : JSONDecimal.Adds (.ofNat 4294967296) (.ofNat 1) Expr.above.value ∧
    JSONDecimal.Adds (.ofNat 4294967296) (Number.ofNat 1).negate Expr.below.value :=
  ⟨JSONDecimal.add_iff.mp (by kernel_rfl),JSONDecimal.add_iff.mp (by kernel_rfl)⟩

theorem exact_model : ∃ e : Engine, ExactAt e 2 32 :=
  ⟨fun _ _ => Number.ofNat (2^32),rfl⟩
end JsProof.Test262.IntlDurationPower
