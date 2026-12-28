import Test262ResourceSymbols

set_option backward.match.sparseCases false
namespace JsProof.Test262.ResourceSymbolsProperties
abbrev Tokens := ResourceSymbols.Tokens
abbrev Program := ResourceSymbols.Program
abbrev lexAll := ResourceSymbols.lexAll
abbrev parse := ResourceSymbols.parse
def check := ResourceSymbols.verify false true
def Pass := ResourceSymbols.Accepted false true

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ResourceSymbols.proved bind comment tokens parsed ok strict

end JsProof.Test262.ResourceSymbolsProperties
