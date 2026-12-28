import Test262BoundIntrinsicRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundIntrinsic
open DescriptorScripts (Modes)

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧
    intact ts = true ∧ reader (ts.map Lex.Token.kind) = some p ∧ Verified helper p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Program}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (_ : m.includes strict = true) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokenized strict,(parsed syntaxOk).1,(parsed syntaxOk).2,
    check_iff.mp evaluated⟩

end JsProof.Test262.BoundIntrinsic
