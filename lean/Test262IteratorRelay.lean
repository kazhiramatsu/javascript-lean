import Test262IteratorRelayRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRelay

def Pass (compare strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ usesCompare p = compare ∧ Verified p

theorem pass {compare : Bool} {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (profile : usesCompare p = compare)
    (accepted : check p = true) (strict : Bool) : Pass compare strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,profile,verified accepted⟩

end JsProof.Test262.IteratorRelay
