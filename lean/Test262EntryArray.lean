import Test262EntryArrayRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryArray
open DescriptorScripts (Modes)

def checkWith (_ : Modes) (support : Support) : List Code → Bool
  | [c] => accepted support c
  | _ => false

def check (m : Modes) (helper : Bool) :=
  checkWith m (if helper then .property else .base)

def Pass (support : Support) (strict : Bool) (effective : String) : Prop :=
  ∃ ts c, LexedWith SearchScripts.lexAll strict effective ts ∧
    restricted ts = true ∧ reader (ts.map Lex.Token.kind) = some c ∧ Verified support c

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Code}
    {m : Modes} {support : Support} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (evaluated : checkWith m support p = true) (strict : Bool) (_ : m.includes strict = true) :
    Pass support strict (script strict src) := by
  obtain ⟨boundary,c,read,rfl⟩ := parsed syntaxOk
  exact ⟨ts,c,lexedWith SearchScripts.lexAll bind comment tokenized strict,
    boundary,read,accepted_sound evaluated⟩

end JsProof.Test262.EntryArray
