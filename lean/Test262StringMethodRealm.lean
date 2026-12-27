import Test262StringMethod

/-! Complete Script check with one fresh realm and a borrowed method. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringMethodRealm
abbrev lexAll := StringMethod.lexAll
abbrev Program := StringMethod.Program
abbrev parse := StringMethod.read true
abbrev check := StringMethod.check

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ StringMethod.Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,StringMethod.verified ok⟩

end JsProof.Test262.StringMethodRealm
