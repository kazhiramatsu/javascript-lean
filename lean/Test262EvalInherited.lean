import Test262EvalInheritedRead

/-!
Only the observed mode is certified for each Script. The other execution mode fails the admission check even if the source is otherwise unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalInherited
def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Checked strict p

theorem pass {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds strict p = true) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(succeeds_iff strict p).mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,lexed,parsed,yes⟩ := ok
  exact ⟨ts,p,lexed,parsed,(succeeds_iff strict p).mpr yes⟩

end JsProof.Test262.EvalInherited
