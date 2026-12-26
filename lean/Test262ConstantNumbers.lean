import Test262Decimal
import Test262Number

/-! The positive numeric constants used by verifyProperty.
ECMA-262 (2025) §§21.3.1 and 23.2. The first two columns give the
published decimal approximations or exact element widths as rationals.
The binary encodings in the final columns are checked against the
independent decimal rounding relation and the exact helper subtraction.
No claim about transcendental approximation error is needed here. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace JsProof.Test262.Constants
open Values

inductive Positive where
  | e | ln10 | ln2 | log10e | log2e | pi | sqrtHalf | sqrt2
  | one | two | four | eight

private def row : Positive → Nat × Nat × Binary64 × Binary64
  | .e        => (27182818284590452354, 10^19, 0x4005bf0a8b145769, 0x3ffb7e151628aed2)
  | .ln10     => (2302585092994046,     10^15, 0x40026bb1bbb55516, 0x3ff4d763776aaa2c)
  | .ln2      => (6931471805599453,     10^16, 0x3fe62e42fefa39ef, 0xbfd3a37a020b8c22)
  | .log10e   => (4342944819032518,     10^16, 0x3fdbcb7b1526e50e, 0xbfe21a42756c8d79)
  | .log2e    => (14426950408889634,    10^16, 0x3ff71547652b82fe, 0x3fdc551d94ae0bf8)
  | .pi       => (31415926535897932,    10^16, 0x400921fb54442d18, 0x400121fb54442d18)
  | .sqrtHalf => (7071067811865476,     10^16, 0x3fe6a09e667f3bcd, 0xbfd2bec333018866)
  | .sqrt2    => (14142135623730951,    10^16, 0x3ff6a09e667f3bcd, 0x3fda827999fcef34)
  | .one      => (1, 1, 0x3ff0000000000000, 0)
  | .two      => (2, 1, 0x4000000000000000, 0x3ff0000000000000)
  | .four     => (4, 1, 0x4010000000000000, 0x4008000000000000)
  | .eight    => (8, 1, 0x4020000000000000, 0x401c000000000000)

def Positive.rational (p : Positive) : Nat × Nat := ((row p).1,(row p).2.1)
def Positive.value (p : Positive) := Number.ofBits (row p).2.2.1
def Positive.trial (p : Positive) := Number.ofBits (row p).2.2.2

theorem Positive.rounded (p : Positive) :
    Decimal.Rounded false p.rational.1 p.rational.2 p.value := by
  apply (Decimal.ofRatio_iff _ _ _ _).mp
  cases p <;> decide +kernel

-- All these positive, finite inputs have an exact binary64 difference
-- with 1, including the three whose trial has a negative sign.
theorem Positive.decrement (p : Positive) :
    ∃ u : Int, 0 < u ∧ NumberOps.numerator (.number p.value) = some u ∧
      NumberOps.numerator (.number p.trial) = some (u - (NumberOps.scale : Int)) := by
  refine ⟨(NumberOps.numerator (.number p.value)).getD 0,?_⟩
  cases p <;> decide +kernel

theorem Positive.different (p : Positive) : p.value ≠ p.trial := by
  intro eq
  obtain ⟨u,_,x,y⟩ := p.decrement
  rw [eq] at x
  have bad := Option.some.inj (x.symm.trans y)
  exact (Int.ne_of_lt (Int.sub_lt_self u (Int.natCast_pos.mpr NumberOps.scale_pos))) bad.symm

def math : String → Option Positive
  | "E" => some .e
  | "LN10" => some .ln10
  | "LN2" => some .ln2
  | "LOG10E" => some .log10e
  | "LOG2E" => some .log2e
  | "PI" => some .pi
  | "SQRT1_2" => some .sqrtHalf
  | "SQRT2" => some .sqrt2
  | _ => none

def width : String → Option Positive
  | "Int8Array" | "Uint8Array" | "Uint8ClampedArray" => some .one
  | "Int16Array" | "Uint16Array" | "Float16Array" => some .two
  | "Int32Array" | "Uint32Array" | "Float32Array" => some .four
  | "BigInt64Array" | "BigUint64Array" | "Float64Array" => some .eight
  | _ => none

end JsProof.Test262.Constants
