import Test262IteratorPowerRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorPower

def Diagnostic (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Findings p

theorem diagnostic_both {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (sampled : p.input = sample)
    (strict : Bool) : Diagnostic strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,findings accepted sampled⟩

end JsProof.Test262.IteratorPower
