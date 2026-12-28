import Test262RegExpCompilePropertiesTerms

/-! Require observed counters, real descriptor installation and
at least one branded call in the full Script. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCompileProperties
abbrev lexAll := RegExpUnicodeScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  let (s,tail) ← Parser.setup (ts.map Lex.Token.kind)
  let cs ← Parser.body s tail.length tail
  guard (cs.any Parser.defines && cs.any Parser.copies && cs.any Parser.observes)
  return ⟨s,cs⟩

end JsProof.Test262.RegExpCompileProperties
