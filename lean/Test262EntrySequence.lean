import Test262EntrySequenceRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.EntrySequence
open DescriptorScripts (Modes)

def check (_ : Modes) (helper : Bool) : List Code → Bool
  | [c] => accepted helper c
  | _ => false

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts c, LexedWith lexAll strict effective ts ∧
    restricted ts = true ∧ reader (ts.map Lex.Token.kind) = some c ∧ Verified helper c

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Code}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (_ : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  obtain ⟨boundary,c,read,rfl⟩ := parsed syntaxOk
  exact ⟨ts,c,lexedWith lexAll bind comment tokenized strict,
    boundary,read,accepted_sound evaluated⟩

end JsProof.Test262.EntrySequence
