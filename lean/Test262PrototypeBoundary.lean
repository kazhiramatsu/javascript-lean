import Test262PrototypeBoundaryRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeBoundary
open DescriptorScripts (Modes)

def check (_ : Modes) (optional : Bool) : List Code → Bool
  | [c] => accepted optional c
  | _ => false

def Pass (optional strict : Bool) (effective : String) : Prop :=
  ∃ ts c, LexedWith lexAll strict effective ts ∧
    restricted ts = true ∧ reader (ts.map Lex.Token.kind) = some c ∧ Verified optional c

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Code}
    {m : Modes} {optional : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (evaluated : check m optional p = true) (strict : Bool) (_ : m.includes strict = true) :
    Pass optional strict (script strict src) := by
  obtain ⟨boundary,c,read,rfl⟩ := parsed syntaxOk
  exact ⟨ts,c,lexedWith lexAll bind comment tokenized strict,
    boundary,read,accepted_sound evaluated⟩

end JsProof.Test262.PrototypeBoundary
