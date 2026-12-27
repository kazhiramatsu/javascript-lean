import Test262StringCaseEvalRun

/-! One guarded comparison. Both the tested call and the optional
diagnostic must be direct eval calls on closed literal scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 11000

namespace JsProof.Test262.StringCaseEval
abbrev lexAll := StringLiteralScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (blockEnd)
open Values (Text)

def call : Reader (Text × Objects.Strings.Casing.Direction)
  | .word "eval" :: .lp :: .text source :: .rp :: .dot :: .word method :: .lp :: .rp :: tail =>
    do
      guard (LiteralEval.single source).isSome
      return ((source,← StringCase.Parser.direction method),tail)
  | _ => none

def diagnostic : Tokens → Option Tokens
  | .text _ :: .sign false :: .lp :: xs => do
    let (_,.rp :: .rp :: rest) ← call xs | none
    blockEnd rest
  | .text _ :: .sign false :: xs => do
    let (_,.rp :: rest) ← call xs | none
    blockEnd rest
  | .text _ :: .rp :: xs => blockEnd xs
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let tokens : TypedArrayBrands.Tokens := ts.map (·.kind)
  let .word "if" :: .lp :: xs := tokens | none
  let ((source,dir),.equal true true :: .text expected :: .rp :: .lc ::
    .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: rest) ←
      Parser.call xs | none
  let [] ← Parser.diagnostic rest | none
  return ⟨source,dir,expected⟩

end JsProof.Test262.StringCaseEval
