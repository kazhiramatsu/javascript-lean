import Test262KeyOperandLex
import Test262NumericText

/-! A contiguous hexadecimal literal has no sign or suffix here.
Keep literal spelling distinct from a runtime numeric string. Only
the latter runs StringNumericLiteral during ToNumber. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.LengthOperand
open KeyOperand (Tokens K)

def readHex (acc count : Nat) : List Char → Nat × Nat × List Char
  | [] => (acc,count,[])
  | c::cs => match NumericText.digit 16 c.toNat with
    | some d => readHex (16*acc+d) (count+1) cs
    | none => (acc,count,c::cs)

def unsigned (c : Char) (cs : List Char) : Option (K × List Char) := do
  match c,cs with
  | '0','x'::xs | '0','X'::xs =>
    let (num,count,tail) := readHex 0 0 xs
    guard (count > 0 && num ≤ 9007199254740991 && !tail.head?.any idPart)
    return (.number num 0,tail)
  | _,_ => KeyOperand.decimalToken c cs

def scan : Nat → Bool → Bool → List Char → Option Tokens
  | 0,_,_,_ => none
  | _+1,_,_,[] => some []
  | n+1,line,restricted,c::cs => do
    if digit c then
      let (tok,t) ← unsigned c cs
      return tok :: (← scan n false false t)
    let (part,t) ← Runtime.Lex.read false line c cs
    match part with
    | .space next =>
      guard (!(restricted && next))
      scan n next restricted t
    | .symbol raw =>
      let tok ← KeyOperand.simple raw
      let checkLine := match tok with | .word "return" => true | _ => false
      return tok :: (← scan n false checkLine t)

def lexAll (body : String) : Result Tokens := do
  let cs := bytes body
  let some ts := scan (cs.length + 1) true false cs
    | reject "syntax" "unsupported length operand"
  return ts

theorem scanned {body : String} {ts : Tokens} (lex : lexAll body = .ok ts) :
    scan ((bytes body).length + 1) true false (bytes body) = some ts := by
  dsimp only [lexAll] at lex
  cases r : scan ((bytes body).length + 1) true false (bytes body) with
  | none => rw [r] at lex; cases lex
  | some a => rw [r] at lex; cases lex; rfl

end JsProof.Test262.LengthOperand
