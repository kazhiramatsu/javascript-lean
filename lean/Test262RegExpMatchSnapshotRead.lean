import Test262RegExpMatchSnapshotTerms

/-! A match-all call precedes the reset or the argument observations.
No callback definition, expected validator or trailing token is skipped. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpMatchSnapshot
abbrev lexAll := RegExpMatchScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens)
open RegExpWord.Parser (fresh)
open RegExpMatchIterator.Parser (receiver)
open BigIntMethod.Parser (blockEnd)
open BoxedMethod.Parser (literal)

def cached (ts : Tokens) : Option Program := do
  let ((r,p),.word obj :: .dot :: .word "lastIndex" :: .gt :: .lc ::
      .word "valueOf" :: .lp :: .rp :: .lc :: .word "return" :: xs) ← receiver [] ts | none
  guard (obj = r)
  let (before,tail) ← literal xs
  let .rc :: .semi :: xs ← blockEnd tail | none
  let (b,.word name :: .dot :: .word "lastIndex" :: .gt :: xs) ← binding [] r xs | none
  guard (name = r)
  let (after,.semi :: xs) ← literal xs | none
  finish p b (.cached before after) xs

def capture : Tokens → Option Program
  | .word "var" :: .word count :: .gt :: .decimal 0 :: .semi ::
      .word "var" :: .word args :: .semi :: xs => do
    guard (fresh ["arguments"] count ∧ fresh ["arguments",count] args)
    let used := ["arguments",count,args]
    let ((r,p),tail) ← receiver used xs
    let (body,tail) ← callback ⟨args,count⟩ r tail
    let (b,tail) ← binding used r tail
    let (checks,tail) ← observations body.slots r tail
    finish p b (.capture body checks) tail
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  let kinds := ts.map Lex.Token.kind
  Parser.cached kinds <|> Parser.capture kinds

end JsProof.Test262.RegExpMatchSnapshot
