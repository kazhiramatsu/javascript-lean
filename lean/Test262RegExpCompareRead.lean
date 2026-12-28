import Test262RegExpCompareRun
import Test262RegExpExecArgumentsTerms

/-! Preserve both argument expressions independently. A previously
bound value is evaluated once, while two direct argument expressions
are evaluated once per call. Accept exactly exec(...) !== null. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpCompare
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens Reader)
open RegExpOperand.Parser (input params)
open RegExpWord.Parser (fresh)
open RegExpOperand (Operand)
open BigIntMethod.Parser (close)

def argument (hoisted saved : Option String) (ts : Tokens) : Option (Use × Tokens) := do
  if let .word id :: .rp :: tail := ts then
    if saved = some id then return (.saved,tail)
  let (arg,tail) ← params hoisted ts
  return (.operand arg,tail)

def call (hoisted saved : Option String) (r : String) : Tokens → Option (Use × Use)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word left :: .dot :: .word "test" :: .lp :: xs => do
    guard (left = r)
    let (a,.comma :: .word right :: .dot :: .word "exec" :: .lp :: tail) ←
      argument hoisted saved xs | none
    guard (right = r)
    let (b,.word "!==" :: .word "null" :: xs) ← argument hoisted saved tail | none
    let [] ← close none xs | none
    return (a,b)
  | _ => none

def pattern (hoisted : Option String) (binding : Option (String × Operand))
    (ts : Tokens) : Option Program := do
  let stored := binding.map Prod.fst
  let ((r,p),tail) ← RegExpCursor.Parser.declaration (hoisted.toList ++ stored.toList) ts
  let (a,b) ← call hoisted stored r tail
  return ⟨hoisted,binding.map Prod.snd,p,a,b⟩

def held (hoisted : Option String) : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: xs => do
    guard (fresh hoisted.toList name)
    let (arg,.semi :: tail) ← input hoisted xs | none
    pattern hoisted (some (name,arg)) tail
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  let (hoisted,xs) ← RegExpOperand.Parser.declaration (ts.map Lex.Token.kind)
  Parser.pattern hoisted none xs <|> Parser.held hoisted xs
end JsProof.Test262.RegExpCompare
