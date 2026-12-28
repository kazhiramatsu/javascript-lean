import Test262RegExpPropertiesTerms

/-! Require the complete query sequence and a direct postfix update.
The scanner rejects line terminators before the adjacent plus signs. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpProperties
abbrev lexAll := RegExpGuardScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  let xs := ts.map Lex.Token.kind
  if let some p := Parser.species xs then return p
  let (own,tail) ← Parser.predicate "hasOwnProperty" xs
  if tail.isEmpty then return .own own
  let (visible,rest) ← Parser.predicate "propertyIsEnumerable" tail
  Parser.loop own visible rest

theorem operator (cs : List Char) :
    RegExpGuardScan.atom false '+' ('+' :: cs) = some (.question,2,cs) ∧
    RegExpGuardScan.atom true '+' ('+' :: cs) = none ∧
    RegExpGuardScan.atom false '?' cs = some (.word "?",1,cs) := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.RegExpProperties
