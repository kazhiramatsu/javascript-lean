import Test262NumericMixedRead

/-!
Both plain and signed alternating digit strings. The assertion is conditional on the implementation choice for bases outside the prescribed set.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericMixed
def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Good p ∧
    (∀ a, Assumes p a → ∃ out, Executes p a out ∧ out.value = .undef ∧
      out.i = 37 ∧ out.j = 10 ∧ out.k0 = 27 ∧ out.k = 37) ∧
    All p NumericPrefix.literal ∧ ¬ All p NumericPrefix.reject

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) := by
  have good := approved_iff.mp ok
  refine ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,good,?_,
    calls good (exact_choice p),refuses_reject good⟩
  intro a assumption
  obtain ⟨out,run,r,i,j,k0,k,_⟩ := effects good assumption
  exact ⟨out,run,r,i,j,k0,k⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spell,read,good,_⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr good⟩

end JsProof.Test262.NumericMixed
