import Test262PrimitiveConstructRead

/-! Complete Script check for direct new probes without an extra helper. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.PrimitiveNew
open PrimitiveConstruct

abbrev lexAll := DataViewNumericScan.lexAll
abbrev Program := PrimitiveConstruct.Program
abbrev check := PrimitiveConstruct.check
def parse := PrimitiveConstruct.Parser.read false

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.PrimitiveNew
