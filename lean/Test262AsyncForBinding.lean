import Test262AsyncForBindingCorrect

/-! Bind the complete effective Script to the FIFO execution and its
    retained state. The helper switch is fixed by the trusted harness. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForBinding

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes helpers

theorem pass {helpers : Bool} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (parsed : parse ts = some p)
    (checked : p.check helpers = true) (strict : Bool) :
    Pass helpers strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokenized strict,parsed,Program.checked checked⟩

theorem Pass.effects {helpers strict : Bool} {source : String}
    (ok : Pass helpers strict source) :
    ∃ ts p first history last r d final,
      LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      Post p helpers first history last r d final := by
  obtain ⟨ts,p,lex,read,checked⟩ := ok
  obtain ⟨first,history,last,r,d,final,effects⟩ := Program.postcondition checked
  exact ⟨ts,p,first,history,last,r,d,final,lex,read,effects⟩

end JsProof.Test262.AsyncForBinding
