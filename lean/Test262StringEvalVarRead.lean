import Test262StringEvalVarRun

/-! Full if/throw assertions. Diagnostic calls occur only on failure.
The lexical eval identifier cannot be rebound by the inner declaration. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringEvalVar
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)
abbrev lexAll := StringCreationScan.lexAll

namespace Parser

def call : Reader Argument
  | .word "String" :: .lp :: .word "undefined" :: .rp :: tail => some (.binding,tail)
  | .word "String" :: .lp :: .word "void" :: .decimal 0 :: .rp :: tail => some (.discard,tail)
  | .word "String" :: .lp :: .word "eval" :: .lp :: .text source ::
      .rp :: .rp :: tail => some (.script source,tail)
  | _ => none

def same : Argument → Argument → Bool
  | .binding,.binding | .discard,.discard => true
  | .script s,.script t => decide (s = t)
  | _,_ => false

def message (a : Argument) : Tokens → Option Tokens
  | .rp :: tail => blockEnd tail
  | .sign false :: .lp :: xs => do
    let (other,.rp :: .rp :: tail) ← call xs | none
    guard (same a other)
    blockEnd tail
  | _ => none

def assertion : Reader (Argument × Text)
  | .word "if" :: .lp :: xs => do
    let (a,.equal true true :: .text expected :: .rp :: .lc :: .word "throw" ::
      .word "new" :: .word "Test262Error" :: .lp :: .text _ :: tail) ← call xs | none
    return ((a,expected),← message a tail)
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let ((.binding,first),xs) ← Parser.assertion (ts.map Lex.Token.kind) | none
  let ((.discard,second),ys) ← Parser.assertion xs | none
  let ((.script source,last),[]) ← Parser.assertion ys | none
  guard (inner source).isSome
  return ⟨first,second,source,last⟩

end JsProof.Test262.StringEvalVar
