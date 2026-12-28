import Test262TypedCtorBuffer

/-! The host supplies one detachment per constructor callback. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedCtorDetach
abbrev Tokens := TypedCtorBuffer.Tokens
abbrev Program := TypedCtorBuffer.Program
def lexAll := TypedCtorBuffer.lexAll
def parse := TypedCtorBuffer.parse
def verify := TypedCtorBuffer.check true
def Pass := TypedCtorBuffer.PassWith true

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  TypedCtorBuffer.both bind comment lex read checked mode

end JsProof.Test262.TypedCtorDetach
