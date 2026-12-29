import Test262TypedPowerLimitRead
import Test262CompoundNumbers
import ObjectCompoundPower
import Test262Reflexivity

/-!
Number::exponentiate is implementation-approximated for this pair. The
exponent is retained until the host gives a value. Both signs and the
outer addition or subtraction use ordinary binary64 arithmetic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedPowerLimit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word number Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises)
open ByteConversions (Column)
open Objects.Compound.Power (Engine Inputs ExactAt)
open ArraySearch (toLength truncate limit)
set_option exponentiation.threshold 4096

def target := Number.ofNat (2^53)
def answer (engine : Engine) := engine (.ofNat 2) (.ofNat 53)

theorem inputs : Inputs 2 53 :=
  ⟨Number.natural_exact (by decide),Number.natural_exact (by decide),
    Number.natural_exact (by decide)⟩

theorem clamped : toLength (truncate target) = limit := by
  rw [target,ArraySearch.trunc_nat (by decide),toLength,Nat.min_eq_right (by decide)]

def Index.eval (x : Number) : Index → Option Number
  | .literal n => some n
  | .power false d => Compound.ArithmeticNumber.sum x (.ofNat d)
  | .power true d => Compound.ArithmeticNumber.sum x.negate (Number.ofNat d).negate

def Index.uses : Index → Bool
  | .literal _ => false
  | .power .. => true

theorem positive : Index.eval target (.power false 2) = some (.ofNat (2^53+2)) := by
  kernel_rfl

theorem negative :
    Index.eval target (.power true 2) = some (Number.ofNat (2^53+2)).negate := by
  kernel_rfl

-- The result of adding one to 2^53 rounds back to 2^53.
theorem tie : Index.eval target (.power false 1) = some target := by kernel_rfl

theorem translated {engine : Engine} (exactAt : ExactAt engine 2 53) (i : Index) :
    i.eval (answer engine) = i.eval target := congrArg (fun x => i.eval x) exactAt
end JsProof.Test262.TypedPowerLimit
