import Test262NumberRangeTerms
import Test262ModuleJSONLex

/-!
Decimal literals with an integer part and an optional exponent.
Reuse the JSON positive decimal scanner only at a leading digit, then
check the Script token boundary. The sign remains a unary operator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateTimeClipValue
open JsProof.Test262.Runtime (Tokens)

def encode (n : Nat) : Int → Nat × Nat
  | .ofNat e => (n * 10^e,0)
  | .negSucc e => (n,e+1)

theorem preserved (n : Nat) (e : Int) :
    Decimal.parts (encode n e).1 (-(Int.ofNat (encode n e).2)) = Decimal.parts n e := by
  cases e with
  | ofNat k =>
    change (n * 10^k * 10^0,1) = (n * 10^k,1)
    rw [Nat.pow_zero,Nat.mul_one]
  | negSucc k => rfl

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | k+1,line,c::cs => do
    if digit c then
      let (p,rest) ← ModuleJSON.Data.decimal (c::cs)
      guard (!p.negative && p.exponent.natAbs ≤ 20)
      guard (!rest.head?.any (fun d => idPart d || d == '.' || d == '\\'))
      let (n,d) := encode p.coefficient p.exponent
      guard (n < 10^20)
      let tok := if d == 0 && n ≤ 2^53 then Runtime.Lexeme.number n else .tenths n d
      return ⟨tok,line⟩::(← scan k false rest)
    let (p,rest) ← NumberRange.piece line c cs
    return p.emit line (← scan k p.after rest)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "dateTimeClipValue" "unsupported date number token"

end JsProof.Test262.DateTimeClipValue
