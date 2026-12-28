import Test262RegExpArrayTerms

/-! A complete array result script has one first call and zero or more
lastIndex rewrites followed by another exec on the original receiver.
A bare literal with no retained binding permits exactly one call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 17000
namespace JsProof.Test262.RegExpArray
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpOperand (Operand)
open RegExpOperand.Parser (setter params)
open RegExpWord.Parser (fresh)

def call (name : Option String) : Reader Operand
  | .dot :: .word "exec" :: .lp :: xs => do
    let (v,.semi :: tail) ← params name xs | none
    return (v,tail)
  | _ => none

def next (n : Names) (r : String) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | k+1,ts => do
    let (v,.word id :: .gt :: .word base :: xs) ← setter n.hoisted r n.used ts | none
    guard (id = n.out ∧ base = r)
    let (arg,.word expected :: tail) ← call n.hoisted xs | none
    guard (expected = n.expected)
    let (want,xs) ← checks n tail
    return ⟨some v,arg,want⟩ :: (← next n r k xs)
  | _,_ => none

def finish (name r : Option String) (p : RegExpSyntax.Literal)
    (out : String) (ts : Tokens) : Option Program := do
  let used := r.toList ++ name.toList
  guard (fresh used out)
  let (v,.word "var" :: .word expected :: tail) ← call name ts | none
  guard (fresh (out :: used) expected)
  let n := Names.mk r out expected name
  let (want,xs) ← checks n tail
  let rest ← match r with
    | some base => next n base xs.length xs
    | none => if xs.isEmpty then some [] else none
  return ⟨name,p,⟨none,v,want⟩ :: rest⟩

def top (name : Option String) (ts : Tokens) : Option Program := do
  let ((r,p),.word "var" :: .word out :: .gt :: .word obj :: tail) ←
    RegExpCursor.Parser.declaration name.toList ts | none
  guard (obj = r)
  finish name (some r) p out tail

def direct (name : Option String) : Tokens → Option Program
  | .word "var" :: .word out :: .gt :: .word pattern :: tail => do
    finish name none (← RegExpSyntax.literal pattern) out tail
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  let (name,kinds) ← RegExpOperand.Parser.declaration (ts.map Lex.Token.kind)
  Parser.direct name kinds <|> Parser.top name kinds

end JsProof.Test262.RegExpArray
