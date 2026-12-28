import Test262ResourceNewTarget

set_option backward.match.sparseCases false
namespace JsProof.Test262.ResourceTargetRealmCase
abbrev Tokens := ResourceNewTarget.Tokens
abbrev Program := ResourceNewTarget.Program
abbrev lexAll := ResourceNewTarget.lexAll
abbrev parse := ResourceNewTarget.parse
def check := ResourceNewTarget.verify true
def Pass := ResourceNewTarget.Accepted true

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ResourceNewTarget.proved bind comment tokens parsed ok strict

end JsProof.Test262.ResourceTargetRealmCase
