import Test262NumericSpacesRead

/-!
Closed numeric loops and U+180E probes for the pristine global parse functions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericSpaces
def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Executes p (finish p)

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,executes_iff.mpr ⟨ok,rfl⟩⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,(executes_iff.mp run).1⟩

theorem Pass.outcome (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
      (finish p).result = .undef ∧ ∀ x, Executes p x ↔ x = finish p := by
  obtain ⟨ts,p,spell,read,checked⟩ := ok.replay
  exact ⟨ts,p,spell,read,by cases p <;> rfl,
    fun _ => executes_iff.trans ⟨And.right,fun h => ⟨checked,h⟩⟩⟩

end JsProof.Test262.NumericSpaces
