import Test262ResourceEffect

set_option backward.match.sparseCases false
namespace JsProof.Test262.ResourceEffectMoveAsync
abbrev Tokens := ResourceEffect.Tokens
abbrev Program := ResourceEffect.Program
abbrev lexAll := ResourceEffect.lexAll
abbrev parse := ResourceEffect.parse
def check := ResourceEffect.verify true true
def Pass := ResourceEffect.Accepted true true

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ResourceEffect.proved bind comment tokens parsed ok strict

end JsProof.Test262.ResourceEffectMoveAsync
