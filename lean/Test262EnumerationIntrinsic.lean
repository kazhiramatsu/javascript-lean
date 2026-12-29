import Test262EnumerationIntrinsicRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerationIntrinsic

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified helper p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program}
    {m : DescriptorScripts.Modes} {helper : Bool}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check m helper p = true) (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted⟩

end JsProof.Test262.EnumerationIntrinsic
