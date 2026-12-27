import Test262Decimal
import TextValue

/-! ECMA-262 §§7.1.4.1, 12.2 and 12.3. A StringNumericLiteral is read
directly from UTF-16 units. Missing grammar parses produce NaN. A well
formed numeral outside the rounding budget has no result, so it cannot
accidentally satisfy a test that expects NaN. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.NumericText
open Values

def space (u : Nat) : Bool :=
  decide (9 ≤ u ∧ u ≤ 13) || u == 32 || u == 0xa0 || u == 0x1680 ||
    decide (0x2000 ≤ u ∧ u ≤ 0x200a) || u == 0x2028 || u == 0x2029 ||
    u == 0x202f || u == 0x205f || u == 0x3000 || u == 0xfeff

def trim (s : Text) : Text :=
  ((s.dropWhile space).reverse.dropWhile space).reverse

def digit (base u : Nat) : Option Nat :=
  let n := if 48 ≤ u ∧ u ≤ 57 then u-48
    else if 65 ≤ u ∧ u ≤ 70 then u-55
    else if 97 ≤ u ∧ u ≤ 102 then u-87
    else base
  if n < base then some n else none

structure Digits where
  value : Nat
  count : Nat
  rest : Text

def scan (base v count : Nat) : Text → Digits
  | [] => ⟨v,count,[]⟩
  | u :: us => match digit base u with
    | none => ⟨v,count,u :: us⟩
    | some n => scan base (v * base + n) (count + 1) us

def sign : Text → Bool × Text
  | 43 :: s => (false,s)
  | 45 :: s => (true,s)
  | s => (false,s)

def power : Text → Option Int
  | [] => some 0
  | 69 :: s | 101 :: s => do
    let (neg,t) := sign s
    let e := scan 10 0 0 t
    guard (e.count > 0 && e.rest.isEmpty)
    return if neg then -(e.value : Int) else e.value
  | _ => none

inductive Literal where
  | infinity (negative : Bool)
  | decimal (negative : Bool) (coefficient : Nat) (exponent : Int)
  | integer (magnitude : Nat)
  deriving DecidableEq

def integer (base : Nat) (s : Text) : Option Literal := do
  let ds := scan base 0 0 s
  guard (ds.count > 0 && ds.rest.isEmpty)
  return .integer ds.value

-- Trailing zeros are not significant under RoundMVResult. Move them
-- into the exponent only while the coefficient exceeds the digit budget.
-- A shift consumes at least one source digit.
def reduce (v : Nat) : Nat → Nat × Nat
  | 0 => (v,0)
  | fuel+1 =>
    if 10^20 ≤ v ∧ v % 10 = 0 then
      let r := reduce (v/10) fuel
      (r.1,r.2+1)
    else (v,0)

def decimal (s : Text) : Option Literal := do
  let (neg,body) := sign s
  if body == [73,110,102,105,110,105,116,121] then return .infinity neg
  let whole := scan 10 0 0 body
  let tail := match whole.rest with
    | 46 :: after => scan 10 whole.value 0 after
    | rest => Digits.mk whole.value 0 rest
  guard (whole.count + tail.count > 0)
  let e ← power tail.rest
  let r := reduce tail.value (whole.count + tail.count)
  return .decimal neg r.1 (e - (tail.count : Int) + r.2)

def parse : Text → Option Literal
  | [] => some (.decimal false 0 0)
  | 48 :: 88 :: s | 48 :: 120 :: s => integer 16 s
  | 48 :: 66 :: s | 48 :: 98 :: s => integer 2 s
  | 48 :: 79 :: s | 48 :: 111 :: s => integer 8 s
  | s => decimal s

def evaluate : Option Literal → Option Number
  | none => some .nan
  | some (.infinity b) => some (if b then .negInfinity else .posInfinity)
  | some (.integer m) => Decimal.ofRatio false m 1
  | some (.decimal b v e) => Decimal.ofParts b v e

def toNumber (s : Text) : Option Number :=
  if s.length ≤ 1024 then evaluate (parse (trim s)) else none

end JsProof.Test262.NumericText
