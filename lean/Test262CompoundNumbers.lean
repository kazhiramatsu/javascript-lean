import ObjectCompoundBinary
import Test262ObjectBoxNumbers
import Test262NumericText
import Test262ObjectBoxRealm

/-!
ECMA-262 §§6.1.6.1 and 7.1.5–7.1.7. Binary64 operands are exact
signed multiples of 2^(-1074). Addition, subtraction, multiplication,
division and remainder round at most once. Shift counts use five bits.
General Number exponentiation is implementation-approximated.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Compound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Compound (Operator Binary Actions Arithmetic)
open ObjectBox (World State Brand lookup put)
set_option exponentiation.threshold 4096

namespace ArithmeticNumber
open ObjectBox (sign)
open NumberOps (numerator scale)

def zero (negative : Bool) : Number :=
  if negative then (Number.ofNat 0).negate else Number.ofNat 0

def infinity (negative : Bool) : Number :=
  if negative then .negInfinity else .posInfinity

def sum (x y : Number) : Option Number := do
  if x.isNaN || y.isNaN then return .nan
  if !x.isFinite then
    if !y.isFinite && sign x != sign y then return .nan
    return x
  if !y.isFinite then return y
  ObjectBox.numeric false x y

def product (x y : Number) : Option Number := do
  if x.isNaN || y.isNaN then return .nan
  if !x.isFinite || !y.isFinite then
    if x.isZero || y.isZero then return .nan
    return infinity (sign x != sign y)
  ObjectBox.numeric true x y

def quotient (x y : Number) : Option Number := do
  if x.isNaN || y.isNaN then return .nan
  let neg := sign x != sign y
  if !x.isFinite then return if !y.isFinite then .nan else infinity neg
  if !y.isFinite then return zero neg
  if y.isZero then return if x.isZero then .nan else infinity neg
  let n ← numerator (.number x)
  let d ← numerator (.number y)
  Decimal.ofRatio neg n.natAbs d.natAbs

def remainder (x y : Number) : Option Number := do
  if !x.isFinite || y.isNaN || y.isZero then return .nan
  if !y.isFinite || x.isZero then return x
  let n ← numerator (.number x)
  let d ← numerator (.number y)
  Decimal.ofRatio (sign x) (n.natAbs % d.natAbs) scale

def truncate (x : Number) : Int :=
  match numerator (.number x) with
  | none => 0
  | some n => n.tdiv scale

def unsigned (x : Number) : Nat := (truncate x % (2^32 : Int)).toNat

def signed (n : Nat) : Int :=
  if n < 2^31 then n else (n : Int) - 2^32

-- Least significant bit first, exactly 32 components at the call site.
def bits : Nat → Nat → List Bool
  | 0,_ => []
  | w+1,n => (n%2 == 1) :: bits w (n/2)

def encode : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * encode bs

def bitwise (op : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | w+1,x,y =>
    (if op (x%2 == 1) (y%2 == 1) then 1 else 0) +
      2 * bitwise op w (x/2) (y/2)

theorem bitwise_bits (op : Bool → Bool → Bool) (w x y : Nat) :
    bitwise op w x y = encode ((bits w x).zipWith op (bits w y)) := by
  induction w generalizing x y with
  | zero => rfl
  | succ w ih =>
    rw [bitwise,ih,bits,bits]
    rfl

def run (x y : Number) : Binary → Option Number
  | .add => sum x y
  | .sub => sum x y.negate
  | .mul => product x y
  | .div => quotient x y
  | .mod => remainder x y
  | .shl => some (.ofInt (signed ((unsigned x <<< (unsigned y % 32)) % 2^32)))
  | .shr => some (.ofInt (signed (unsigned x) / (2 : Int)^(unsigned y % 32)))
  | .ushr => some (.ofNat (unsigned x >>> (unsigned y % 32)))
  | .band => some (.ofInt (signed (bitwise (· && ·) 32 (unsigned x) (unsigned y))))
  | .bxor => some (.ofInt (signed (bitwise (· != ·) 32 (unsigned x) (unsigned y))))
  | .bor => some (.ofInt (signed (bitwise (· || ·) 32 (unsigned x) (unsigned y))))
  | .exp =>
    if y.isNaN then some .nan
    else if y.isZero then some (.ofNat 1)
    else if x.isNaN then some .nan
    else none

variable {x y out : Number} {n d : Int}

theorem division_rounded (xnum : numerator (.number x) = some n)
    (ynum : numerator (.number y) = some d) (nz : y.isZero = false)
    (ok : run x y .div = some out) :
    Decimal.Rounded (sign x != sign y) n.natAbs d.natAbs out := by
  have xf : x.isFinite = true := (NumberOps.isFinite_numerator (.number x)).mpr
    (by rw [xnum]; rfl)
  have yf : y.isFinite = true := (NumberOps.isFinite_numerator (.number y)).mpr
    (by rw [ynum]; rfl)
  have xn : x.isNaN = false := by cases x <;> first | rfl | cases xf
  have yn : y.isNaN = false := by cases y <;> first | rfl | cases yf
  rw [run,quotient,xn,yn,xf,yf,nz,xnum,ynum] at ok
  exact (Decimal.ofRatio_iff _ _ _ _).mp ok

theorem remainder_rounded (xnum : numerator (.number x) = some n)
    (ynum : numerator (.number y) = some d) (xnz : x.isZero = false)
    (ynz : y.isZero = false) (ok : run x y .mod = some out) :
    Decimal.Rounded (sign x) (n.natAbs % d.natAbs) scale out := by
  have xf : x.isFinite = true := (NumberOps.isFinite_numerator (.number x)).mpr
    (by rw [xnum]; rfl)
  have yf : y.isFinite = true := (NumberOps.isFinite_numerator (.number y)).mpr
    (by rw [ynum]; rfl)
  have yn : y.isNaN = false := by cases y <;> first | rfl | cases yf
  rw [run,remainder,xf,yn,ynz,yf,xnz,xnum,ynum] at ok
  exact (Decimal.ofRatio_iff _ _ _ _).mp ok

theorem shift_bound (y : Number) : unsigned y % 32 < 32 :=
  Nat.mod_lt _ (by decide)

theorem no_approximation (base exponent : Number) (n : exponent.isNaN = false)
    (nz : exponent.isZero = false) (b : base.isNaN = false) :
    run base exponent .exp = none := by
  rw [run,n,nz,b]; rfl
end ArithmeticNumber
end JsProof.Test262.Compound
