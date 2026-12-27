import Test262BinaryBits
import Test262BigIntRadix

/-!
BigInt arithmetic and abrupt completions. Integer division truncates
towards zero. A negative shift is the opposite shift. The resource
limits on materialized values decline unsupported operations, while
ECMAScript exceptions remain explicit outcomes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)
open ObjectBox (World State)

inductive Fault where
  | typeError | rangeError | referenceError
  deriving DecidableEq, Repr, Lean.ToExpr

abbrev Result (α : Type) := Option (Except Fault α)

namespace Big

def shift (x y : Int) : Option Int :=
  if y.natAbs ≤ 4096 then
    if y < 0 then some (x / (2 : Int)^y.natAbs)
    else some (x * (2 : Int)^y.natAbs)
  else none

def run (op : Binary) (x y : Int) : Option (Except Fault Int) := do
  match op with
  | .add => return .ok (x+y)
  | .sub => return .ok (x-y)
  | .mul => return .ok (x*y)
  | .div => if y = 0 then return .error .rangeError else return .ok (x.tdiv y)
  | .mod => if y = 0 then return .error .rangeError else return .ok (x.tmod y)
  | .ushr => return .error .typeError
  | .shl => return .ok (← shift x y)
  | .shr => return .ok (← shift x (-y))
  | .band => return .ok (band x y)
  | .bxor => return .ok (bxor x y)
  | .bor => return .ok (bor x y)
  | .exp =>
    if y < 0 then return .error .rangeError
    if x = 0 then return .ok (if y = 0 then 1 else 0)
    if x = 1 then return .ok 1
    if x = -1 then return .ok (if y % 2 = 0 then 1 else -1)
    guard (decide ((x.natAbs.log2+1)*y.toNat ≤ 8192))
    return .ok (x^y.toNat)

theorem zero_divisor (x : Int) :
    run .div x 0 = some (.error .rangeError) ∧ run .mod x 0 = some (.error .rangeError) :=
  ⟨rfl,rfl⟩

theorem negative_exponent (x : Int) (neg : y < 0) : run .exp x y = some (.error .rangeError) := by
  rw [run,ite_eq_left neg]
  rfl

theorem quotient (nz : y ≠ 0) :
    run .div x y = some (.ok z) ↔ z = x.tdiv y := by
  rw [run,ite_eq_right nz]
  constructor
  · intro ok; cases ok; rfl
  · intro eq; rw [eq]; rfl

theorem quotient_magnitude (nz : y ≠ 0) (ok : run .div x y = some (.ok z)) :
    z.natAbs = x.natAbs / y.natAbs := by
  rw [quotient nz |>.mp ok]
  exact Int.natAbs_tdiv x y

theorem remainder (nz : y ≠ 0) :
    run .mod x y = some (.ok z) ↔ z = x.tmod y := by
  rw [run,ite_eq_right nz]
  constructor
  · intro ok; cases ok; rfl
  · intro eq; rw [eq]; rfl

theorem unsigned (x y : Int) : run .ushr x y = some (.error .typeError) := rfl

theorem opposite (x y : Int) : run .shr x y = run .shl x (-y) := rfl

theorem negative_shift (neg : y < 0) (bound : y.natAbs ≤ 4096) :
    run .shl x y = some (.ok (x / (2 : Int)^y.natAbs)) := by
  rw [run,shift,ite_eq_left bound,ite_eq_left neg]
  rfl

theorem unbounded_sign (x y : Int) (k : Nat) :
    bit (band x y) k = (bit x k && bit y k) ∧
    bit (bor x y) k = (bit x k || bit y k) ∧
    bit (bxor x y) k = (bit x k ^^ bit y k) :=
  ⟨combine_bit _ _ _ _,combine_bit _ _ _ _,combine_bit _ _ _ _⟩

end Big

end JsProof.Test262.BinaryScript
