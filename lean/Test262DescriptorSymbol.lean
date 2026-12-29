import Test262DescriptorSymbolRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorSymbol

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : Program} {m : DescriptorScripts.Modes}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check m p = true) (strict : Bool) (required : m.includes strict = true) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted strict required⟩

end JsProof.Test262.DescriptorSymbol
