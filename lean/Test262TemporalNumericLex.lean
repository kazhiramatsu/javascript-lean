import Test262TemporalNumericRun
import Test262ObjectBoxLex

/-!
Only the wrapper scanner consumes decimal number tokens. Its tenths
constructor stores an entire coefficient and the number of digits after
the decimal point. The Runtime one-digit representation must not enter
this parser. Keep the sign of zero and use the binary64 rounding proof.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalNumeric
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)

abbrev Tokens := TemporalLex.Tokens
open TemporalLex (take Reader)
open TemporalInvalid (big tag diagnostic)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'`'::cs => do
    let (scope,t) ← diagnostic 0 cs
    return ⟨.js (.word (tag scope)),line⟩ :: (← scan fuel false t)
  | fuel+1,line,c::cs => do
    if digit c then
      if let some (n,t) := big c cs then
        return ⟨.big n,line⟩ :: (← scan fuel false t)
      let ([num],t) ← ObjectBox.Scanner.numeric c cs | none
      return ⟨.js num,line⟩ :: (← scan fuel false t)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => scan fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan fuel false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Temporal number token"

def fraction (negative : Bool) (coefficient places : Nat) : Option Number :=
  Decimal.ofParts negative coefficient (-Int.ofNat places)

theorem rounded {negative coefficient places x}
    (ok : fraction negative coefficient places = some x) :
    Decimal.Rounded negative coefficient (10^places) x := by
  have h := ((Decimal.ofParts_iff _ _ _ _).mp ok).2.2
  cases places with
  | zero =>
    change Decimal.Rounded negative (coefficient * 1) 1 x at h
    rw [Nat.mul_one] at h
    exact h
  | succ n => exact h

def literal (ts : Tokens) : Option (Number × Tokens) := do
  let sign := take [.minus] ts
  let ⟨.js k,_⟩::t := sign.getD ts | none
  match k with
  | .number n =>
    guard (n ≤ 2^53)
    let x := Number.ofNat n
    return (if sign.isSome then x.negate else x,t)
  | .tenths c places => return (← fraction sign.isSome c places,t)
  | _ => none

end JsProof.Test262.TemporalNumeric
