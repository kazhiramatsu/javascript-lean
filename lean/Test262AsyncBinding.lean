import Test262AsyncBindingEffects

/-! The source judgement binds all effective script bytes and the original
    observer to a verified lifecycle. The harness selects propertyHelper
    explicitly. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncBinding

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
    ∃ ts p ready d, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      Execution p helpers ready d ∧ Setup p ready ∧
      Destructuring.global (reported d).data p.counter = some (.num p.expected) ∧
      (reported d).host.reports = [Async.undef] ∧
      ∀ n, p.run helpers n = some (.normal,reported d) ↔ 2 ≤ n := by
  obtain ⟨ts,p,lex,decoded,ready,d,run⟩ := ok
  exact ⟨ts,p,ready,d,lex,decoded,run,run.effects.1,run.counter,rfl,run.replay⟩

end JsProof.Test262.AsyncBinding
