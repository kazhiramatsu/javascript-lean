import Test262ObjectLocaleRead

/-!
Use the ordinary Script scanner. Additional punctuation is recognized
only when byte-adjacent. A message template has one final substitution of
the bound label and no escapes. The scanner rejects any other template.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ArrayLocaleLex
open JsProof.Test262.Runtime (Tokens Lexeme)

def message : List Char → Option (List Char)
  | [] => none
  | c::cs =>
    if c = '$' then
      match cs with
      | '{'::'l'::'a'::'b'::'e'::'l'::'}'::'`'::rest => some rest
      | _ => none
    else if c.toNat < 32 || 126 < c.toNat || c = '\\' || c = '`' then none
    else message cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'!'::'='::'='::cs =>
    (scan n false cs).map fun rest => ⟨.word "!==",line⟩::rest
  | n+1,line,'.'::'.'::'.'::cs =>
    (scan n false cs).map fun rest => ⟨.word "...",line⟩::rest
  | n+1,line,'`'::cs => do
    return ⟨.word "#label",line⟩::(← scan n false (← message cs))
  | n+1,line,c::cs => do
    let (p,t) ← Runtime.Lex.read false line c cs
    return p.emit line (← scan n p.after t)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 65536 then reject "syntax" "locale script too large" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported locale invocation token"
  | some ts => .ok ts

end JsProof.Test262.ArrayLocaleLex
