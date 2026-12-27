import Test262StringCaseProjectionRun
import Test262StringCaseCheckGuard

/-! Every projection must refer to the declared pair of variables.
The final diagnostic may concatenate a sequence of bracket reads
using nonnegative safe integer literal indices. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringCaseProjection
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open BigIntMethod.Parser (blockEnd)

def message (lhs rhs : String) : Nat → Tokens → Option Tokens
  | _,.rp :: tail => blockEnd tail
  | n+1,.sign false :: .text _ :: rest => message lhs rhs n rest
  | n+1,.sign false :: .word obj :: .lb :: .decimal k :: .rb :: rest => do
    guard ((obj = lhs ∨ obj = rhs) ∧ k ≤ 9007199254740991)
    message lhs rhs n rest
  | _,_ => none

def indexed (lhs rhs : String) : Tokens → Option Nat
  | .word "if" :: .lp :: .word a :: .lb :: .decimal i :: .rb :: .equal true true ::
    .word b :: .lb :: .decimal j :: .rb :: .rp :: .lc :: .word "throw" ::
    .word "new" :: .word "Test262Error" :: .lp :: .text _ :: tail => do
    guard (a = lhs ∧ b = rhs ∧ i = j ∧ i ≤ 9007199254740991)
    let [] ← message lhs rhs tail.length tail | none
    return i
  | _ => none

def program : Tokens → Option Program
  | .word "var" :: .word lhs :: .gt :: .text x :: .dot :: .word method ::
    .lp :: .rp :: .semi :: .word "var" :: .word rhs :: .gt :: .text want :: .semi :: xs => do
    guard (Realm.scriptIdentifier lhs && StringCaseChecks.Parser.fresh [lhs] rhs)
    let d ← StringCase.Parser.direction method
    let xs ← StringCaseChecks.Parser.projection lhs rhs "length" xs
    let xs ← StringCaseChecks.Parser.projection lhs rhs "index" xs
    let xs ← StringCaseChecks.Parser.projection lhs rhs "input" xs
    return ⟨x,d,want,← indexed lhs rhs xs⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.program (StringCalls.Parser.kinds false ts)

end JsProof.Test262.StringCaseProjection
