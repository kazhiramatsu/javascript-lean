import Test262Suppression

set_option backward.match.sparseCases false
namespace JsProof.Test262.SuppressionConstructor
abbrev Tokens := Suppression.Tokens
abbrev Program := Suppression.Program
abbrev lexAll := Suppression.lexAll
abbrev parse := Suppression.parse
def check := Suppression.verify .helper
def Pass := Suppression.Accepted .helper

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  Suppression.proved bind comment tokens parsed ok strict

end JsProof.Test262.SuppressionConstructor
