import Test262TypedSearch

/-! The host supplies one detachment per search callback. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedSearchDetach
abbrev Tokens := TypedSearch.Tokens
abbrev Program := TypedSearch.Program
def lexAll := TypedSearch.lexAll
def parse := TypedSearch.parse
def verify := TypedSearch.check true
def Pass := TypedSearch.PassWith true

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  TypedSearch.both bind comment lex read checked mode

end JsProof.Test262.TypedSearchDetach
