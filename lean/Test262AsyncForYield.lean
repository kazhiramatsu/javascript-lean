import Test262AsyncForYieldEffects

set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForYield

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ tokens p, LexedWith lexAll strict effective tokens ∧
    parse tokens = some p ∧ p.Passes strict

theorem pass {src header body : String} {tokens : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok tokens) (parsed : parse tokens = some p)
    (checked : p.all = true) (strict : Bool) :
    Pass strict (script strict src) := by
  rw [Program.all,Bool.and_eq_true] at checked
  refine ⟨tokens,p,lexedWith lexAll bind comment tokenized strict,parsed,?_⟩
  cases strict with
  | false => exact Program.checked checked.1
  | true => exact Program.checked checked.2

theorem Pass.effects {strict : Bool} {source : String} (h : Pass strict source) :
    ∃ ts p s jobs t obs, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      Post p strict s jobs t obs := by
  obtain ⟨ts,p,lex,read,checked⟩ := h
  obtain ⟨s,jobs,t,obs,post⟩ := Program.postcondition checked
  exact ⟨ts,p,s,jobs,t,obs,lex,read,post⟩

end JsProof.Test262.AsyncForYield
