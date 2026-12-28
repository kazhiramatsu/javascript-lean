import Test262ReferenceCounterRead

/-!
Two Script modes share the original non-directive tokens. The strict directive also controls the receiver and arguments behavior inside each function body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceCounter
def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ Read.script ts = some (p,[]) ∧ Runs strict p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parse_iff.mp parsed,(check_iff strict).mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ran⟩ := ok
  exact ⟨ts,p,tokens,parse_iff.mpr parsed,(check_iff strict).mpr ran⟩

end JsProof.Test262.ReferenceCounter
