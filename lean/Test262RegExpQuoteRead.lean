import Test262RegExpQuoteTerms

/-! A complete Script with one eval and a nonempty assertion list. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpQuote
abbrev lexAll := RegExpDelimiterScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  let .word "var" :: .word name :: .gt :: xs := ts.map Lex.Token.kind | none
  guard (Realm.scriptIdentifier name)
  let (source,rest) ← Parser.expression [] xs
  guard (compile source.args.pattern source.args.code).isSome
  let (rows,[]) ← Parser.rows name (rest.length+1) rest | none
  guard (!rows.isEmpty)
  return ⟨name,source,rows⟩

end JsProof.Test262.RegExpQuote
