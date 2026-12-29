import Test262HTMLDDAFromRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.HTMLDDAFrom

def Pass (b : Branch) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.branch = b ∧ Verified p

theorem pass {b : Branch} {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (branch : p.branch = b) (accepted : check p = true) (strict : Bool) : Pass b strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,branch,verified accepted⟩

end JsProof.Test262.HTMLDDAFrom
