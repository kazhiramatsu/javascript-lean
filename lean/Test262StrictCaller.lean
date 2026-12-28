import Test262StrictCallerRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.StrictCaller

def Pass (dynamic : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll true effective ts ∧ parse ts = some p ∧ Verified dynamic p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program} {dynamic : Bool}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (accepted : check dynamic p = true) : Pass dynamic (script true src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex true,read,verified accepted⟩

end JsProof.Test262.StrictCaller
