import ObjectStringSearchEqual
import Test262StringLiteralScan
import Test262StringSearch

/-! Complete Script check for raw UTF-16 String search. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSearchUnits
abbrev Program := StringSearch.Program
abbrev parse := StringSearch.parse
abbrev check := StringSearch.check
abbrev lexAll := StringLiteralScan.lexAll

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ StringSearch.Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : StringLiteralScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,StringSearch.verified ok⟩

end JsProof.Test262.StringSearchUnits
