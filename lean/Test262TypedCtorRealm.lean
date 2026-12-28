import Test262TypedCtorProto

/-! A single additional realm is supplied by the pinned Test262 host. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedCtorRealm
abbrev Tokens := TypedCtorProto.Tokens
abbrev Program := TypedCtorProto.Program
def lexAll := TypedCtorProto.lexAll
def parse := TypedCtorProto.parse
def verify := TypedCtorProto.check true
def Pass := TypedCtorProto.PassWith true

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  TypedCtorProto.both bind comment lex read checked mode

end JsProof.Test262.TypedCtorRealm
