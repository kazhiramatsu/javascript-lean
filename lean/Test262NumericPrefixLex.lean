import Test262NumericPrefixProgram
import Test262RuntimeLex
import Test262NumericPrefixRound

/-!
Statement-level decimal and fractional literals use the checked Test262
lexer on a complete ASCII numeric span. The surrounding tokens come from
the shared Script lexer. Adjacent identifier characters are forbidden.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericPrefix
open JsProof.Values JsProof.Objects

open JsProof.Test262.Runtime (Lexeme Input)
inductive Item where
  | raw (l : Lexeme)
  | numeral (n : Number)
  | different
  deriving Repr,DecidableEq,Lean.ToExpr

abbrev Tokens := List Item
namespace Read
abbrev Parser (A : Type) := Tokens → Option (A × Tokens)

def numericStart (c : Char) (rest : Input) :=
  digit c || c == '.' && rest.head?.any digit

def runChars : Input → Input × Input
  | [] => ([],[])
  | c::cs =>
    if digit c || c == '.' || c == 'e' || c == 'E' || c == '+' || c == '-' then
      let (left,t) := runChars cs
      (c::left,t)
    else ([],c::cs)

def numeral (chars : Input) : Option Number := do
  let .ok [⟨kind,_,_⟩] := Lex.lexAll (String.ofList chars) | none
  match kind with
  | .decimal m => DecimalToken.read m
  | .fraction m e => Decimal.ofParts false m e
  | _ => none

def number (c : Char) (rest : Input) : Option (Number × Input) := do
  let (digits,t) := runChars rest
  guard (!t.head?.any idPart)
  let n ← numeral (c::digits)
  return (n,t)

-- Runtime.Lex.read handles quoted strings and all comments. The no-LT
-- restriction after throw also applies to line breaks inside comments.
def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,_,'!'::'='::'='::tail => do
      return .different :: (← scan n false tail)
  | n+1,thrown,c::cs => do
    if numericStart c cs then
      let (v,t) ← number c cs
      return .numeral v :: (← scan n false t)
    let (step,t) ← Runtime.Lex.read false false c cs
    match step with
    | .symbol l =>
      let tail ← scan n (l == .word "throw") t
      return .raw l :: tail
    | .space newLine =>
      guard (!(thrown && newLine))
      scan n thrown t

end Read

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Read.scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "numeric-prefix" "unsupported token"

end JsProof.Test262.NumericPrefix
