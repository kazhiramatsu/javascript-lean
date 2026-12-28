import Test262EntryFailureRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryFailure
open DescriptorScripts (Modes)

def check (_ : Modes) (helper : Bool) : List Code → Bool
  | [c] => !helper && accepted c
  | _ => false

def Pass (helper strict : Bool) (effective : String) : Prop :=
  helper = false ∧ ∃ ts c, LexedWith SearchScripts.lexAll strict effective ts ∧
    restricted ts = true ∧ reader (ts.map Lex.Token.kind) = some c ∧ Verified c

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Code}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (_ : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  obtain ⟨boundary,c,read,rfl⟩ := parsed syntaxOk
  obtain ⟨off,ok⟩ := Bool.and_eq_true_iff.mp evaluated
  exact ⟨(Bool.not_eq_true' _).mp off,ts,c,lexedWith SearchScripts.lexAll bind comment tokenized strict,
    boundary,read,accepted_sound ok⟩

end JsProof.Test262.EntryFailure
