import Test262Uint8GuardRead

/-!
Each source and mode is bound to the selected helper family and the same immutable program syntax.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Guard
open JsProof.Values JsProof.Objects

def Pass (profile : Profile) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ p.profile = profile ∧ Runs p

theorem verified {raw header body : String} {ts p profile}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved profile p = true) (strict : Bool) :
    Pass profile strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass profile strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved profile p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

theorem Pass.effects (ok : Pass profile strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ ts.map Runtime.Token.lexeme = Read.terms p ∧
    p.profile = profile ∧ Effects p := by
  obtain ⟨ts,p,spelling,hit,shape,checked⟩ := ok
  exact ⟨ts,p,spelling,parsed hit,shape,checked.effect⟩

end JsProof.Test262.Uint8Guard
