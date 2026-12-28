import Test262RegExpSplitClampRun

/-! The inherited method body can use this, primitive data and fresh
records. It cannot shadow the literal, subject or result names. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpSplitClamp
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open RegExpWord.Parser (fresh)
open RegExpSplitBorrow.Parser (fixed)
open RegExpProtocol.Parser (computed)
open RegExpSplitDynamic.Parser (execBody)

def method : Reader RegExpSplitDynamic.Body
  | .word "RegExp" :: .dot :: .word "prototype" :: .dot :: .word "exec" :: .gt :: xs => do
    let (b,.semi :: tail) ← execBody {} none xs | none
    return (b,tail)
  | _ => none

def call (rx arg : String) : Reader String
  | .word "var" :: .word result :: .gt :: .word owner :: xs => do
    guard (owner = rx ∧ fresh (rx :: arg :: fixed) result)
    let .lp :: .word name :: .rp :: .semi :: tail ← computed .split xs | none
    guard (name = arg)
    return (result,tail)
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word rx :: .gt :: .word spelling :: .semi ::
      .word "var" :: .word arg :: .gt :: .text subject :: .semi :: ts => do
    guard (fresh fixed rx && fresh (rx :: fixed) arg)
    let p ← RegExpParts.literal spelling
    let (b,rest) ← method ts
    let (out,xs) ← call rx arg rest
    let (g,tail) ← RegExpItems.Parser.goal out xs
    let (gs,[]) ← RegExpParts.Parser.goals out tail.length tail | none
    return ⟨p,subject,b,g :: gs⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpSplitClamp
