import Test262RegExpSequenceTerms

/-! A complete Script with a literal regexp, a computed subject
and an independent expected array. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.RegExpSequence
open TypedArrayBrands (Tokens)

def read (ts : Tokens) : Option Program := do
  let (cs,seen,.word "var" :: .word left :: .gt :: .word pat :: .dot :: .word "exec" ::
      .lp :: rest) ← commands ts.length [] ts | none
  let (s,.rp :: .semi :: .word "var" :: .word right :: .gt :: .lb :: tail) ←
    expr seen rest | none
  guard (fresh seen left && fresh (left :: seen) right)
  let pattern ← RegExpPatternSource.literal pat
  let (goal,more) ← target seen right tail
  let names ← suffix seen left right more
  return ⟨cs,names,⟨pattern,s⟩,goal⟩

abbrev lexAll := RegExpDelimiterScan.lexAll
def parse (ts : Lex.Tokens) := read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpSequence
