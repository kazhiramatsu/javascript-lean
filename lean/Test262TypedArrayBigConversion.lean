import Test262TypedArrayBigRead

/-! Check direct typed-array BigInt writes through the full Script source. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayBigConversion

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (BigIntScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : BigIntScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true)
    (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.TypedArrayBigConversion
