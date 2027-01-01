import NumberArithmetic
import Test262ObjectBoxRealm

/-!
Keep the arithmetic independent of the profile's object realm. The
public theorem names below are real declarations because the Test262
kernel audit checks fully qualified names, including after imports.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Compound.ArithmeticNumber
open Values Objects
open ObjectBox (sign)
open NumberOps (numerator scale)

export BinaryArithmetic (zero infinity sum product quotient remainder truncate
  unsigned signed bits encode bitwise run)

theorem bitwise_bits (op : Bool → Bool → Bool) (w x y : Nat) :
    bitwise op w x y = encode ((bits w x).zipWith op (bits w y)) :=
  BinaryArithmetic.bitwise_bits op w x y

variable {x y out : Number} {n d : Int}

theorem division_rounded (xnum : numerator (.number x) = some n)
    (ynum : numerator (.number y) = some d) (nz : y.isZero = false)
    (ok : run x y .div = some out) :
    Decimal.Rounded (sign x != sign y) n.natAbs d.natAbs out :=
  BinaryArithmetic.division_rounded xnum ynum nz ok

theorem remainder_rounded (xnum : numerator (.number x) = some n)
    (ynum : numerator (.number y) = some d) (xnz : x.isZero = false)
    (ynz : y.isZero = false) (ok : run x y .mod = some out) :
    Decimal.Rounded (sign x) (n.natAbs % d.natAbs) scale out :=
  BinaryArithmetic.remainder_rounded xnum ynum xnz ynz ok

theorem shift_bound (y : Number) : unsigned y % 32 < 32 :=
  BinaryArithmetic.shift_bound y

theorem no_approximation (base exponent : Number) :
    run base exponent .exp = none ↔ NumberExponent.Approximation base exponent :=
  BinaryArithmetic.no_approximation base exponent

end JsProof.Test262.Compound.ArithmeticNumber
