import Test262CallParameterRead

/-!
Script-only certificates. The source requires non-strict mode. Each candidate has either a rest default containing direct eval or an ordinary nested function with a contextual yield identifier.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallParameter
open JsProof.Test262.Runtime (Tokens)

def Pass (strict : Bool) (src : String) :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨mode,ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨mode,ts,p,tokens,parsed,check_iff.mpr ok⟩

theorem Pass.result {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ grammar ts = some (p,[]) ∧
      Observed p := by
  obtain ⟨mode,ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨mode,ts,p,tokens,parse_iff.mp parsed,ok⟩

theorem no_strict (src : String) : ¬Pass true src := fun h => Bool.noConfusion h.1

end JsProof.Test262.CallParameter
