import Test262StringNumberSplitPowerRead

/-! Complete Script check for numeric split and Math.pow. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNumberSplitPower
def Pass (powers : List (Nat × Nat)) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringSplitPowerScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ operands p = powers ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {powers : List (Nat × Nat)} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : StringSplitPowerScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (uses : operands program = powers)
    (ok : check program = true) : Pass powers strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,uses,verified ok⟩

end JsProof.Test262.StringNumberSplitPower
