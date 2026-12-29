import Test262MethodConstructorsCore

set_option backward.match.sparseCases false
namespace JsProof.Test262.MethodConstructors

abbrev Pass := Constructors.Pass library

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  Constructors.pass library joined comment lex (read parsed).1 (read parsed).2 accepted strict

end JsProof.Test262.MethodConstructors
