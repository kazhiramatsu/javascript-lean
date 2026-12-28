import Test262AnnexRealmRead

/-!
Both Script modes are covered. Host evalScript is a new Script within the caller's Realm. The inner script does not inherit the original Script's Use Strict Directive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexRealm
abbrev lex := AsyncFromSync.lexAll

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed strict p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict).mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,toks,parsed,result⟩ := ok
  exact ⟨ts,p,toks,parsed,(check_iff strict).mpr result⟩

theorem Pass.arguments {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ Linked ts p ∧ Observed strict p := by
  obtain ⟨ts,p,toks,parsed,result⟩ := ok
  exact ⟨ts,p,toks,linked parsed,result⟩

end JsProof.Test262.AnnexRealm
