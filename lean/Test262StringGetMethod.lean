import Test262StringGetMethodRead

/-! Complete Script check for String GetMethod loops with primitive and ordinary fallback. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000

namespace JsProof.Test262.StringGetMethod
def Pass (kind : Helper) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpArrowScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified kind p

theorem pass_cut {kind : Helper} {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpArrowScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check kind program = true) : Pass kind strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.StringGetMethod
