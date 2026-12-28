import Test262RegExpSeriesTerms

/-! A single replacement observes every result selected by the
callback. The optional assertion is restricted to the same receiver
or the same captured dispatch variable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSeries
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open BigIntMethod.Parser (close)
open BoxedMethod.Parser (literal)

def first (rx count : String) : Reader Plan
  | .decimal 0 :: .semi :: xs => branches rx count xs
  | .word "false" :: .semi :: xs => do
    if let some ((name,fs),tail) := index (rx :: count :: fixed) xs then
      return ← captured rx count (some (name,fs)) tail
    captured rx count none xs
  | _ => none

def post (rx count : String) : Tokens → Option Post
  | [] => some .complete
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
      .word obj :: .dot :: .word "lastIndex" :: .comma :: xs => do
    guard (rx = obj)
    let (d,tail) ← literal xs
    let [] ← close none tail | none
    return .offset d
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name :: .comma :: xs => do
    guard (name = count)
    let (d,tail) ← literal xs
    let [] ← close none tail | none
    return .count d
  | _ => none

def read : Tokens → Option Program
  | .word "var" :: .word rx :: .gt :: .word pat :: .semi ::
      .word "var" :: .word count :: .gt :: xs => do
    guard (fresh fixed rx ∧ fresh (rx :: fixed) count)
    let src ← RegExpSyntax.literal pat
    let (p,tail) ← first rx count xs
    let (probe,rest) ← RegExpResult.Parser.probe rx tail
    return ⟨src,count,p,probe,← post rx count rest⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpSeries
