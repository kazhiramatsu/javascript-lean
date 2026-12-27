import Test262StringTrimJoinRun

/-! The two bindings must be fresh and distinct. Only the first
may be reused in the second initializer. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.StringTrimJoin
open TypedArrayBrands (Tokens)
open BigIntMethod.Parser (close)
open StringTrim.Parser (legal beginSame)
open StringPlus.Parser (sum)
abbrev lexAll := StringCreationScan.lexAll

def read : Tokens → Option Program
  | .word "var" :: .word first :: .gt :: xs => do
    guard (legal first)
    let (original,.semi :: .word "var" :: .word next :: .gt :: ys) ← sum none xs | none
    guard (legal next && first != next)
    let (padded,.semi :: zs) ← sum (some first) ys | none
    let .word name :: .dot :: .word "trim" :: .lp :: .rp :: .comma ::
      .word expected :: last ← beginSame zs | none
    guard (name = next ∧ expected = first)
    let [] ← close none last | none
    return ⟨original,padded⟩
  | _ => none

def parse (ts : Lex.Tokens) := read (ts.map Lex.Token.kind)

end JsProof.Test262.StringTrimJoin
