import Test262StringMatchCreationRead

/-! Complete Script check for nullish matchAll fallback calls. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringMatchCreation
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringFlagsScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : StringFlagsScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.StringMatchCreation
