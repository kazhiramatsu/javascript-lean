import Test262IntlConstructionSyntax
import ObjectIntlOptionRange

/-!
Read contiguous decimal BigInt tokens and assertion-only templates
with exactly one substitution of an identifier. The distinct synthetic
words cannot be spelled by identifier tokens. The parser checks the
captured identifier against the for-of binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReject
open Values Objects


abbrev Tokens := Runtime.Tokens
open JsProof.Test262.Runtime (Lexeme)

private def bigDigits : Nat → List Char → Option (Nat × List Char)
  | n,'n'::t => if t.head?.any idPart then none else some (n,t)
  | n,d::t => if digit d then bigDigits (10*n + (d.toNat - 48)) t else none
  | _,[] => none

private def big (c : Char) (t : List Char) : Option (Nat × List Char) := do
  guard (digit c && !(c = '0' && t.head?.any digit))
  bigDigits (c.toNat - 48) t

private def stop : List Char → Option (List Char)
  | [] => none
  | '`'::t => some t
  | c::t =>
    if c.toNat < 32 || 126 < c.toNat || c = '$' || c = '\\' then none
    else stop t

private def template : List Char → Option (String × List Char)
  | '$'::'{'::c::t => do
    let (.symbol (.word name),'}'::rest) ← Runtime.Lex.read false false c t | none
    return (name,← stop rest)
  | _ => none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    let (name,t) ← template cs
    return ⟨.word "#message",line⟩::⟨.word name,false⟩::(← scan n false t)
  | n+1,line,c::cs => do
    if let some (v,t) := big c cs then
      return ⟨.word "#big",line⟩::⟨.number v,false⟩::(← scan n false t)
    let (part,rest) ← Runtime.Lex.read false line c cs
    return part.emit line (← scan n part.after rest)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 65536 then reject "syntax" "large Intl rejection script" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported Intl rejection token"
  | some ts => .ok ts

end JsProof.Test262.IntlReject
