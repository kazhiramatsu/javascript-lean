import Test262WhiteScriptRead

/-!
The original body and the two direct-eval policies use the same scanner.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhiteScript
def Pass (helper strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed helper p

theorem verified {raw header body : String} {ts p helper}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved helper p = true) (strict : Bool) :
    Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass helper strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved helper p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩


theorem Pass.source (ok : Pass helper strict src) :
    ∃ header body ts p, src = script strict (header ++ body) ∧
      headerOK header = true ∧ WhiteLex.Scanned false (bytes body) ts ∧
      parse ts = some p ∧ Observed helper p := by
  obtain ⟨ts,p,⟨header,body,join,head,read⟩,parse,passed⟩ := ok
  exact ⟨header,body,ts,p,join,head,WhiteLex.scanned read,parse,passed⟩

end JsProof.Test262.WhiteScript
