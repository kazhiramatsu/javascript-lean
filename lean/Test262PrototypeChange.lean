import Test262PrototypeChangeRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeChange
open DescriptorScripts (Modes)

def check (_ : Modes) (optional : Bool) (items : List Item) := accepts optional items

def Pass (optional strict : Bool) (effective : String) : Prop :=
  ∃ ts items, LexedWith lexAll strict effective ts ∧ parse ts = some items ∧
    items.any observation = true ∧ ∃ out, Runs (initial optional items) items out

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Item}
    {m : Modes} {optional : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (evaluated : check m optional p = true) (strict : Bool) (_ : m.includes strict = true) :
    Pass optional strict (script strict src) := by
  exact ⟨ts,p,lexedWith lexAll bind comment tokenized strict,syntaxOk,accepted evaluated⟩

end JsProof.Test262.PrototypeChange
