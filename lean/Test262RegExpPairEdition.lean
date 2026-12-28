import Test262RegExpPairEditionRead

/-! Dual-edition Script diagnostic for Unicode exec at a trailing surrogate. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegExpPairEdition
def Mismatch (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem mismatch_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpUnicodeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Mismatch strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.RegExpPairEdition
