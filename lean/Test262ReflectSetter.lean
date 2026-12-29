import Test262ReflectSetterRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectSetter
open DescriptorScripts (Modes)

def check (m : Modes) (helper : Bool) : List Code → Bool
  | [c] => !helper && (!m.includes false || (run false c).isSome) &&
      (!m.includes true || (run true c).isSome)
  | _ => false

theorem verified {c : Code} {m : Modes} {helper strict : Bool}
    (ok : check m helper [c] = true) (requested : m.includes strict = true) :
    helper = false ∧ ∃ final, Executed strict c final := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨allowed,sloppy⟩,strictOk⟩ := ok
  refine ⟨(Bool.not_eq_true' _).mp allowed,?_⟩
  have accepted : (run strict c).isSome = true := by
    cases strict
    · rw [requested] at sloppy; exact sloppy
    · rw [requested] at strictOk; exact strictOk
  cases eq : run strict c with
  | none => rw [eq] at accepted; cases accepted
  | some t => exact ⟨t,executed eq⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts c, LexedWith lexAll strict effective ts ∧
    restricted ts = true ∧ reader (kinds ts) = some c ∧
    helper = false ∧ ∃ final, Executed strict c final

theorem pass {src header body : String} {ts : Lex.Tokens} {p : List Code}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (syntaxOk : parse ts = some p)
    (evaluated : check m helper p = true) (strict : Bool) (requested : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  obtain ⟨boundary,c,read,rfl⟩ := parsed syntaxOk
  exact ⟨ts,c,lexedWith lexAll bind comment tokenized strict,boundary,read,verified evaluated requested⟩

end JsProof.Test262.ReflectSetter
