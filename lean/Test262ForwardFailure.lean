import Test262ForwardFailureRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardFailure

def Pass (remote strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified remote p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program} {remote : Bool}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check remote p = true) (strict : Bool) : Pass remote strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted⟩

end JsProof.Test262.ForwardFailure
