import Test262IntlSignProgram
import Test262IntlNumeralLex

/-!
Require contiguous decimal literals, ellipsis and ++. Bind the template
arguments in the scripts to their precise spelling. Quoted values decode
to UTF-16, including localized symbols and nonbreaking spaces.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSign
open Values Objects


abbrev Tokens := Runtime.Tokens
namespace Read
abbrev Words := List Runtime.Lexeme
abbrev text := IntlNumeral.Read.text
abbrev template := IntlNumeral.Read.template

def token (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '0','.'::'0'::'0'::'0'::'1'::t => some (.symbol (.word "#tiny"),t)
  | '0','.'::'0'::'1'::t => some (.symbol (.word "#hundredth"),t)
  | '.','.'::'.'::t => some (.symbol (.word "..."),t)
  | '<',t => some (.symbol (.word "#<"),t)
  | _,_ => IntlNumeral.Read.sourceToken line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_::_ => none
  | n+1,line,c::cs => do
    let (p,t) ← token line c cs
    return p.emit line (← scan n p.after t)

end Read

def lexAll (body : String) : Result Tokens :=
  match Read.scan (body.utf8ByteSize+1) false (bytes body) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported sign display token"
end JsProof.Test262.IntlSign
