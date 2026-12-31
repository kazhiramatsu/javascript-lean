import Test262FunctionNativeSpellingsRun

set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionNativeSpellings

def Diagnostic (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Both p

theorem diagnostic {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (strict : Bool) : Diagnostic strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,alternatives parsed⟩

end JsProof.Test262.FunctionNativeSpellings
