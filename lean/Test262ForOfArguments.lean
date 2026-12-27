import Test262ForOfArgumentsRead

/-!
The Script itself must be sloppy. An inner function can be strict.
The selected body always observes as many elements as the call supplied.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Arguments
def Pass (source : String) : Prop :=
  ∃ ts p, LexedWith lex false source ts ∧ read ts = some p ∧ Proven p

theorem pass {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read ts = some p)
    (ok : check p = true) : Pass (script false raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {source} (ok : Pass source) :
    ∃ ts p xs t, LexedWith lex false source ts ∧ read ts = some p ∧ check p = true ∧
      History p xs t ∧ (∀ v ∈ xs, v.value = v.rhs) ∧ p.invocation.actuals.length = p.count ∧
      xs.length = p.count ∧ t.Length p.count := by
  obtain ⟨ts,p,lexed,parsed,h⟩ := ok
  obtain ⟨xs,t,run,same,n,count,len⟩ := h.exact
  exact ⟨ts,p,xs,t,lexed,parsed,check_iff.mpr h,history_iff.mp run,same,n,count,len⟩

end JsProof.Test262.ForOf.Arguments
