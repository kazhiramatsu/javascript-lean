import Test262ForInEvalProof
import Test262ForInEvalInner

/-!
The replay includes both the outer Script and the exact contents of direct eval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInEval
def lex := ForInGuard.lex

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Decoded ts p ∧ Observed strict p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,decoded parsed,(check_iff strict).mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,_,result⟩ := ok
  exact ⟨ts,p,lexed,parsed,(check_iff strict).mpr result⟩

end JsProof.Test262.ForInEval
