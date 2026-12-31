import Test262FunctionNamePropertyRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionNameProperty

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p ∧ Contrast p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (different : signal p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted,contrasted different⟩

end JsProof.Test262.FunctionNameProperty
