import Test262RegExpLastIndexRun
import Test262RegExpBirthTerms
import Test262SymbolDescriptorRead

/-! A single fresh binding and exactly four literal descriptor
fields in any order, without aliases, duplicates or options. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLastIndex

abbrev lexAll := RegExpScan.lexAll

def parse (ts : Lex.Tokens) : Option Program := do
  let (b,.word "verifyProperty" :: .lp :: .word name :: .comma ::
      .text key :: .comma :: .lc :: tail) ←
    RegExpBirth.Parser.declaration (ts.map Lex.Token.kind) | none
  guard (name = b.name ∧ Objects.Key.string key = Objects.RegExpExec.lastKey)
  let f ← SymbolDescriptor.Parser.readFields 4 {} tail
  return ⟨b,← f.value,← f.writable,← f.enumerable,← f.configurable⟩

end JsProof.Test262.RegExpLastIndex
