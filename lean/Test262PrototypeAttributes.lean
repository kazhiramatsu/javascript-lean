import Test262PrototypeAttributesRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeAttributes
open DescriptorScripts (Modes)

def check (_ : Modes) (helper : Bool) : List Code → Bool
  | [c] => helper && (run c).isSome
  | _ => false

def Pass (helper strict : Bool) (effective : String) : Prop :=
  helper = true ∧ ∃ ts c out, LexedWith lexAll strict effective ts ∧
    reader (ts.map Lex.Token.kind) = some c ∧ Verified c out

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Code}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (_ : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  obtain ⟨c,which,rfl⟩ := parsed syntaxOk
  obtain ⟨enabled,ok⟩ := Bool.and_eq_true_iff.mp evaluated
  cases ran : run c with
  | none => rw [ran] at ok;cases ok
  | some out =>
    exact ⟨enabled,ts,c,out,lexedWith lexAll bind comment tokenized strict,which,verified ran⟩

end JsProof.Test262.PrototypeAttributes
