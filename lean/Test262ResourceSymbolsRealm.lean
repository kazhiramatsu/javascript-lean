import Test262ResourceSymbols

set_option backward.match.sparseCases false
namespace JsProof.Test262.ResourceSymbolsRealm
abbrev Tokens := ResourceSymbols.Tokens
abbrev Program := ResourceSymbols.Program
abbrev lexAll := ResourceSymbols.lexAll
abbrev parse := ResourceSymbols.parse
def check := ResourceSymbols.verify true false
def Pass := ResourceSymbols.Accepted true false

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ResourceSymbols.proved bind comment tokens parsed ok strict

end JsProof.Test262.ResourceSymbolsRealm
