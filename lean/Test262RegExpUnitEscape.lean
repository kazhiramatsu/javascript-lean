import Test262RegExpUnitEscapeRead

/-! Complete Script check for Unicode fixed escape and class boundaries. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUnitEscape
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ cuts ts p, LexedWith (RegExpTemplateBlocks.lexCut cuts) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body : String} {cuts : RegExpTemplateBlocks.Pieces} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpTemplateBlocks.lexCut cuts body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨cuts,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.RegExpUnitEscape
