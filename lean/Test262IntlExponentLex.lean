import Test262IntlExponentAnswer

/-!
Decimal fractions require contiguous digits. Bind every spelling as one
token, not as a member expression. Whole literals retain the shared
numeric lexer and canonical leading-zero restrictions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlExponent
open Values Objects


namespace Read
abbrev Chars := List Char

def digits : Chars → Chars × Chars
  | [] => ([],[])
  | c::cs =>
    if digit c then
      let (more,tail) := digits cs
      (c::more,tail)
    else ([],c::cs)

def decimal (name : String) := Runtime.Lexeme.word ("#decimal:" ++ name)

def fraction (c : Char) (cs : Chars) : Option (Runtime.Lexeme × Chars) := do
  guard (digit c)
  let (more,'.'::d::ds) := digits cs | none
  guard (digit d && !(c == '0' && !more.isEmpty))
  let (rest,tail) := digits ds
  guard (!tail.head?.any idStart)
  return (decimal (String.ofList (c::more ++ '.'::d::rest)),tail)

def scan : Nat → Bool → Chars → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs => do
    if c = '{' then
      if let some (k,v,rest) := IntlSignParts.Read.record cs then
        let tail ← scan n false rest
        return ⟨.word "#part",line⟩::⟨.str k,false⟩::⟨.str v,false⟩::tail
    if let some (val,t) := fraction c cs then
      let rest ← scan n false t
      return ⟨val,line⟩::rest
    let (p,t) ← IntlSign.Read.token line c cs
    return p.emit line (← scan n p.after t)
end Read

def lexAll (body : String) : Result Tokens :=
  match Read.scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported decimal table token"

end JsProof.Test262.IntlExponent
