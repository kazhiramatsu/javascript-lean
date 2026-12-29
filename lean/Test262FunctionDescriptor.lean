import Test262FunctionDescriptorRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionDescriptor

def Pass (dynamic strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified dynamic p

theorem pass {dynamic : Bool} {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check dynamic p = true) (strict : Bool) : Pass dynamic strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted⟩

end JsProof.Test262.FunctionDescriptor
