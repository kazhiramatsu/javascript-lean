import Test262IntlSignLex

/-!
Compress the adjacent property syntax to an unforgeable token and two
string tokens. Both values go through the regular UTF-16 literal decoder.
No comments or whitespace are discarded inside a matched property name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSignParts
open Values Objects


abbrev Tokens := Runtime.Tokens
namespace Read

def record : List Char → Option (Text × Text × List Char)
  | '"'::'t'::'y'::'p'::'e'::'"'::':'::'"'::cs => do
    let (kind,','::'"'::'v'::'a'::'l'::'u'::'e'::'"'::':'::'"'::tail) ←
      Text.quoted '"' cs | none
    let (value,'}'::rest) ← Text.quoted '"' tail | none
    return (kind,value,rest)
  | _ => none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs => do
    if c = '{' then
      if let some (k,v,rest) := record cs then
        let suffixTokens ← scan n false rest
        return ⟨.word "#part",line⟩::⟨.str k,false⟩::⟨.str v,false⟩::suffixTokens
    let (p,t) ← IntlSign.Read.token line c cs
    return p.emit line (← scan n p.after t)

end Read

def lexAll (body : String) : Result Tokens :=
  match Read.scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported number part syntax"

end JsProof.Test262.IntlSignParts
