import Test262DescriptorFactoryRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorFactory

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧ parse ts = some p ∧
    Completes strict helper p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Item}
    {m : DescriptorScripts.Modes} {helper : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (read : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (required : m.includes strict = true) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith SearchScripts.lexAll bind comment tokenized strict,read,
    check_iff.mp evaluated strict required⟩

end JsProof.Test262.DescriptorFactory
