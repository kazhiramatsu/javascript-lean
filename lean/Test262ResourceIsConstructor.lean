import Test262ResourceConstruct

set_option backward.match.sparseCases false
namespace JsProof.Test262.ResourceIsConstructor
abbrev Tokens := ResourceConstruct.Tokens
abbrev Program := ResourceConstruct.Program
abbrev lexAll := ResourceConstruct.lexAll
abbrev parse := ResourceConstruct.parse
def check := ResourceConstruct.verify true
def Pass := ResourceConstruct.Accepted true

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ResourceConstruct.proved bind comment tokens parsed ok strict

end JsProof.Test262.ResourceIsConstructor
