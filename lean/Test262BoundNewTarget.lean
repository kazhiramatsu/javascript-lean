import Test262BoundNewTargetRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundNewTarget
open DescriptorScripts (Modes)

def check (_ : Modes) (helper : Bool) : List Code → Bool
  | [c] => !helper && accepted c
  | _ => false

def Pass (helper strict : Bool) (effective : String) : Prop :=
  helper = false ∧ ∃ ts c, LexedWith lexAll strict effective ts ∧
    reader (ts.map Lex.Token.kind) = some c ∧ Verified c

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Code}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (_ : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  obtain ⟨c,which,rfl⟩ := parsed syntaxOk
  obtain ⟨enabled,ok⟩ := Bool.and_eq_true_iff.mp evaluated
  exact ⟨(Bool.not_eq_true' _).mp enabled,ts,c,lexedWith lexAll bind comment tokenized strict,
    which,accepted_sound ok⟩

end JsProof.Test262.BoundNewTarget
