import Test262StringCustomTerms

/-! A single final construction is observed either after normal return
or under a literal-string catch. The remainder must be empty. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.StringCustom
abbrev lexAll := StringCreationScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open BigIntMethod.Parser (blockEnd)
open StringHint.Parser (legal)

def goal (used : List String) (subject : String) : Tokens → Option Goal
  | .word "try" :: .lc :: xs => do
    let (name,.word "throw" :: .word "new" :: .word "Test262Error" :: .lp ::
      .text _ :: .rp :: tail) ← creation used subject xs | none
    let .word "catch" :: .lp :: .word err :: .rp :: .lc :: .word "if" :: .lp ::
      .word id :: .equal true true :: .text answer :: rest ← blockEnd tail | none
    guard (legal err ∧ !used.contains err ∧ name ≠ err ∧ id = err)
    let [.rc] ← StringCreation.Parser.diagnostic err rest | none
    return .thrown answer
  | xs => do
    let (name,tail) ← creation used subject xs
    let (tests,[]) ← StringCreation.Parser.tests name (tail.length+1) tail | none
    guard (!tests.isEmpty)
    return .checks tests

def program (ts : Tokens) : Option Program := do
  let ((used,subject,base),tail) ← target ts
  let (writes,rest) ← assignments subject (tail.length+1) tail
  return ⟨base,writes,← goal used subject rest⟩

end Parser
def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.StringCustom
