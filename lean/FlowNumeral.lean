import FlowSyntax
import Test262NumeralLex
import Test262NumberText
import Test262RoundMV

/-!
Numeric literals in strict source text. The Test262 shape and spelling
judgments reject legacy integer notation and misplaced separators.
Small unsigned integers have an exact fast path. Longer decimals are
usable only when all permitted RoundMVResult choices agree with the
exact coefficient. BigInts never pass through a Number.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option exponentiation.threshold 4096
namespace JsProof.Flow.Reader.Numeric
open Values (Number Text)
open Test262

inductive TokenValue where
  | small (n : Nat)
  | rounded (n : Number)
  | bigint (n : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

def TokenValue.value : TokenValue → Val
  | .small n => num n
  | .rounded n => .primitive (.number n)
  | .bigint n => big (.ofNat n)

def TokenValue.property : TokenValue → Option Key
  | .small n | .bigint n => some (key (toString n))
  | .rounded n => (NumberText.render n).map .string

def stable (c : Nat) (e : Int) : Option Number :=
  if Decimal.admitted c e then Decimal.ofParts false c e
  else RoundMV.evaluate ⟨false,c,e⟩

def deliver : NumericText.Literal → Option TokenValue
  | .integer n =>
    if n ≤ 2^53 then some (.small n)
    else (Decimal.ofRatio false n 1).map .rounded
  | .decimal false n e =>
    if e = 0 ∧ n ≤ 2^53 then some (.small n)
    else (stable n e).map .rounded
  | _ => none

def finish (bigint : Bool) (base : Nat) (digits : Text) : Option TokenValue := do
  if bigint then
    let .integer n ← NumericText.integer base digits | none
    return .bigint n
  deliver (← Numeral.magnitude base digits)

def read (bigint : Bool) (input : Text) : Option TokenValue := do
  let form ← Numeral.shape input
  guard (!form.legacy)
  let digits ← Numeral.strip form.base false form.digits
  finish bigint form.base digits

def parse (cs : List Char) : Option TokenValue :=
  match cs.reverse with
  | 'n' :: rev => read true (rev.reverse.map Char.toNat)
  | _ => read false (cs.map Char.toNat)

/-- Stop before a property access dot. Only the first decimal dot
before the exponent can be part of a number. A sign belongs to the
token exactly after a decimal exponent marker. Keep invalid suffixes
for the grammar check instead of silently dropping them. -/
def tail (decimal : Bool) : Bool → Bool → List Char → List Char × List Char
  | _,_,[] => ([],[])
  | point,sign,c::cs =>
    if idPart c || (point && c == '.') || (sign && (c == '+' || c == '-')) then
      let exponent := decimal && (c == 'e' || c == 'E')
      let more := point && !exponent && c != 'n' && c != '.'
      let (taken,rest) := tail decimal more exponent cs
      (c::taken,rest)
    else ([],c::cs)

def take (c : Char) (cs : List Char) : List Char × List Char :=
  let decimal := Numeral.Scanner.decimalForm c cs
  let (taken,rest) := tail decimal (decimal && c != '.') false cs
  (c::taken,rest)

end JsProof.Flow.Reader.Numeric
