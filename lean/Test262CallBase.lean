import Test262CallBaseEffects

/-!
The with statement is legal only in non-strict code. Both visible declarations and both fixture assertions must be read before the mode-specific coverage claim is constructed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallBase
def Pass (strict : Bool) (src : String) :=
  strict = false ∧ ∃ ts p, LexedWith lex false src ts ∧ parse ts = some p ∧ Effects p

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,(check_iff p).mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨rfl,ts,p,tokens,parsed,steps⟩ := ok
  exact ⟨rfl,ts,p,tokens,parsed,(check_iff p).mpr steps⟩

end JsProof.Test262.CallBase
