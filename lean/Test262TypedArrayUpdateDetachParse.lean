import Test262TypedArrayUpdateDetachCallback

/-! Source selection is by grammar. Explicit and conversion-triggered
detachment both require the unmodified direct constructor factory. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdateDetach

def parse (ts : Lex.Tokens) : Option Program := do
  let (ctx,tail) ← Parser.setup (TypedArrayUpdate.Parser.kinds false ts)
  Parser.explicitDetach ctx tail <|> Parser.conversion ctx tail

end JsProof.Test262.TypedArrayUpdateDetach
