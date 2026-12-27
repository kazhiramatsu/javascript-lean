import Test262StringBorrowedRun
import Test262TypedArrayConversionScan

/-! Infer one method name, then check the entire token list again
against that selection. The second form accepts exactly two strict
inequalities linked by a lexical logical OR. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.StringBorrowed
abbrev lexAll := TypedArrayConversionScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open StringCalls (Method)
open StringLoan.Parser (call scope)
open StringScripts.Parser (Scope)
open BigIntMethod.Parser (blockEnd)

def key : Tokens → Option Method
  | .dot :: .word name :: .lp :: _ => Method.resolve name
  | _ :: ts => key ts
  | [] => none

def condition (env : Scope) (name : String) : Reader StringLoan.Guard
  | .lp :: ts => do
    let (g,.equal true true :: rest) ← call env name ts | none
    let (d,.rp :: tail) ← BoxedMethod.Parser.literal rest | none
    return (⟨g,d⟩,tail)
  | _ => none

def message (env : Scope) (name : String) : Tokens → Option Tokens
  | .text _ :: .rp :: xs => blockEnd xs
  | .text _ :: .sign false :: xs => do
    let (_,.sign false :: .text _ :: .sign false :: more) ← call env name xs | none
    let (_,.rp :: tail) ← call env name more | none
    blockEnd tail
  | _ => none

def either (name : String) (ts : Tokens) : Option StringLoan.Program := do
  let (setup,env,.word "if" :: .lp :: xs) ← scope name ts | none
  let (a,.logical .orOp :: tail) ← condition env name xs | none
  let (b,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
    .lp :: msg) ← condition env name tail | none
  let [] ← message env name msg | none
  return ⟨setup,a,[b]⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let xs := StringCalls.Parser.kinds false ts
  let m ← Parser.key xs
  let guards ← StringLoan.Parser.program m.name ts <|> Parser.either m.name xs
  return ⟨m,guards⟩

end JsProof.Test262.StringBorrowed
