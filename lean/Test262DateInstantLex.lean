import Test262DateWhole
import Test262TemporalAccessorRead

/-!
Decimal Numbers with a nonnegative exponent must reduce to exact
integers. Separated integers and BigInts use the common Temporal
scanner. In particular separators cannot bridge a decimal point or
appear before the BigInt suffix. There are no numeric string rewrites.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateInstant
open TemporalLex (Tokens Atom)

def number (c : Char) (cs : List Char) : Option (Atom × List Char) := do
  guard (digit c)
  if let some (n,t) := DateWhole.integral c cs then return (.js (.number n),t)
  let (tok,tail) ← if c = '0' then TemporalAccessor.finishNumber 0 cs
    else TemporalAccessor.tailNumber (c.toNat-48) cs
  guard (!tail.head?.any (fun d => d == '.' || d == '\\' || d.toNat ≥ 128))
  match tok with
  | .big n => return (.big n,tail)
  | .js (.number n) =>
    guard (n ≤ 9007199254740991)
    return (tok,tail)
  | _ => none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,c::cs => do
    if digit c then
      let (token,t) ← number c cs
      return ⟨token,line⟩ :: (← scan n false t)
    let (part,t) ← Runtime.Lex.read false line c cs
    match part with
    | .space after => scan n after t
    | .symbol k => return ⟨.js k,line⟩ :: (← scan n false t)

def lexAll (s : String) : Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "dateInstant" "unsupported Date conversion token"

end JsProof.Test262.DateInstant
