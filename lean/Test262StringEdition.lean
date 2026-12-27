import Test262StringEditionRead

/-! A diagnostic for the primitive protocol gate change. The two outcomes
are tied to the same Script and initial heap. Neither is counted as a
positive conformance test. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringEdition
def Mismatch (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem mismatch_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Mismatch strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.StringEdition
