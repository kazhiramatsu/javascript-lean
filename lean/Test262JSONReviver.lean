import Test262JSONReviverRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONReviver

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.ordered = helper ∧ Verified p

theorem pass {helper : Bool} {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (family : p.ordered = helper) (accepted : check p = true) (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,family,verified accepted⟩

end JsProof.Test262.JSONReviver
