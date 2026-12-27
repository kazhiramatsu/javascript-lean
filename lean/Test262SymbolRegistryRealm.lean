import Test262SymbolRegistryRead

/-! Complete Script check for one additional realm sharing the symbol registry. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolRegistryRealm
open SymbolRegistryScript

abbrev lexAll := DataViewNumericScan.lexAll
abbrev Program := SymbolRegistryScript.Program
abbrev check := SymbolRegistryScript.check
def parse := SymbolRegistryScript.Parser.read true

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

end JsProof.Test262.SymbolRegistryRealm
