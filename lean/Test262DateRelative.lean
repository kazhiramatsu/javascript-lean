import Test262DateRelativeRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.DateRelative

def Pass (helper : String) (strict : Bool) (effective : String) : Prop :=
  Declared helper ∧ ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body helper : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (constants : DateRelative.helper helper = true)
    (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨declared constants,ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted⟩

end JsProof.Test262.DateRelative
