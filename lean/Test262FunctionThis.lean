import Test262FunctionThisRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionThis

def Pass (remote strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified remote strict p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program} {remote : Bool}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check remote p = true) (strict : Bool)
    (enabled : remote = true ∨ strict = true) : Pass remote strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted enabled⟩

end JsProof.Test262.FunctionThis
