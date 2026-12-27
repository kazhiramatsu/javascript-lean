import Test262WrapperRead
import Test262WrapperEffects

/-! Complete Script check for unconditional wrapper conversion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.WrapperConversion

abbrev Program := Wrappers.Program
abbrev lexAll := WrapperScan.lexAll
abbrev parse := Wrappers.Parser.read
def check := Wrappers.check false

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (WrapperScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Wrappers.Verified false p ∧
      ∃ t, ∀ host, Wrappers.Executes host p.family p.body Wrappers.initial t

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : WrapperScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,Wrappers.verified ok,
    Wrappers.independent_execution (Wrappers.verified ok)⟩

end JsProof.Test262.WrapperConversion
