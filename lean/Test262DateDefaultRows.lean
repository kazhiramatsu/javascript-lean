import Test262DateDefaultRowsRun

/-! Complete Script check for two-realm Date default conversion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000

namespace JsProof.Test262.DateDefaultRows
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b c d ts p, LexedWith (lexFour a b c d) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b c d : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexFour a b c d body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨a,b,c,d,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.DateDefaultRows
