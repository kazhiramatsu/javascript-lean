import Test262RegExpOverrideTerms

/-! The outer throw would raise Test262Error. A successful
instanceof SyntaxError observation requires earlier failure while
computing the right operand of string concatenation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOverride
abbrev lexAll := RegExpUnicodeScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  let (binding,.word "try" :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
    .lp :: .text _ :: .sign false :: .lp :: rest) ←
      Parser.declaration (ts.map Lex.Token.kind) | none
  Parser.invocation binding rest

end JsProof.Test262.RegExpOverride
