import Test262JSONContext

/-! Extend the Script scanner by strict inequality and diagnostic
template literals containing a single leading identifier substitution
and plain ASCII text. No source interpolation can execute arbitrary
code. Preserve restricted line breaks before ++ and after return. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.JSONSourceLex
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input)

def suffixChars : List Char → Option (List Char)
  | [] => none
  | c::cs =>
    if c.toNat = 96 then some cs
    else if c.toNat < 32 || c.toNat > 126 || c.toNat = 92 || c.toNat = 36 then none
    else suffixChars cs

def message : List Char → Option (String × List Char)
  | '$'::'{'::c::cs => do
    guard (idStart c)
    let (.symbol (.word name),'}'::rest) ← Runtime.Lex.read false false c cs | none
    return (name,← suffixChars rest)
  | _ => none

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,'!'::'='::'='::tail => do
    return ⟨.word "#strictNe",line⟩ :: (← scan fuel false tail)
  | fuel+1,line,c::cs => do
    if c.toNat = 96 then
      let (name,tail) ← message cs
      return ⟨.word "#template",line⟩ :: ⟨.word name,false⟩ :: (← scan fuel false tail)
    if digit c then
      let (xs,rest) ← ObjectBox.Scanner.numeric c cs
      return ObjectBox.Scanner.emit line xs (← scan fuel false rest)
    let (p,rest) ← NumberRange.piece line c cs
    return p.emit line (← scan fuel p.after rest)

def lexAll (s : String) : JsProof.Result Tokens :=
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "jsonSource" "unsupported JSON source observer token"

def input (tokens : Tokens) : Option Input := do
  guard (tokens.all fun t => !(t.line && decide (t.lexeme = .increment)))
  JSONReviver.separated tokens

end JsProof.Test262.JSONSourceLex
