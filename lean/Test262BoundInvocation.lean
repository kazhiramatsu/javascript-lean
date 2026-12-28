import Test262BoundInvocationRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundInvocation

def Completes (strict : Bool) (p : Program) :=
  p.observations.isEmpty = false ∧ wellScoped p = true ∧ ∃ s, bind p = some s ∧
    s.binding.args = p.bound.map bindingValue ∧ Meets strict p s

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Completes strict p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨seen,s,made,bound,both⟩ := check_iff.mp accepted
  exact ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,seen,
    (scope parsed).2,s,made,bound,both strict⟩

end JsProof.Test262.BoundInvocation
