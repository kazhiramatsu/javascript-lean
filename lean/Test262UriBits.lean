import Test262UriBitsField
import Test262RuntimeLex
import Test262NumericText

/-!
Bitwise, arithmetic and comparison tokens for the URI octet loops. Comments retain line information. No new token can be assembled from non-contiguous bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriBits
open JsProof.Test262.Runtime (Lexeme Tokens Input)
open JsProof.Test262.Runtime.Lex (Part)
namespace Read

/-- Only two through six hexadecimal digits are needed. An identifier
continuation or a seventh digit is rejected, including at a limit. -/
def more : Nat → Nat → Input → Option (Nat × Input)
  | _,acc,[] => some (acc,[])
  | 0,acc,c::cs => if idPart c then none else some (acc,c::cs)
  | n+1,acc,c::cs =>
    match NumericText.digit 16 c.toNat with
    | some i => more n (16*acc+i) cs
    | none => if idPart c then none else some (acc,c::cs)

def part (line : Bool) (c : Char) (cs : Input) : Option (Part × Input) :=
  match c,cs with
  | '0','x'::a::b::rest => do
    let x ← NumericText.digit 16 a.toNat
    let y ← NumericText.digit 16 b.toNat
    let (value,tail) ← more 4 (16*x+y) rest
    return (.symbol (.number value),tail)
  | '!','='::'='::xs => some (.symbol (.word "!=="),xs)
  | '<','='::xs => some (.symbol (.word "<="),xs)
  | '<',_ => some (.symbol (.word "<"),cs)
  | '>','='::xs => some (.symbol (.word ">="),xs)
  | '>','>'::'>'::_ | '>','>'::'='::_ => none
  | '>','>'::xs => some (.symbol (.word ">>"),xs)
  | '>',_ => some (.symbol (.word ">"),cs)
  | '/','/'::_ | '/','*'::_ | '&','&'::_ => Runtime.Lex.read false line c cs
  | '/','='::_ | '&','='::_ => none
  | '/',_ => some (.symbol (.word "/"),cs)
  | '&',_ => some (.symbol (.word "&"),cs)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,x::xs => do
      let (p,tail) ← part line x xs
      let rem ← scan n p.after tail
      return p.emit line rem

end Read

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Read.scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "URI" "unsupported byte-loop token"

end JsProof.Test262.UriBits
