import Test262AnnexConflictRead

/-!
NoStrict web-compatible eval. Conflicting nested lexical bindings prevent creation of a var alias with the same name. Each of the two probes checks the current environment, not a textual prediction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexConflict
abbrev lex := AsyncFromSync.lexAll

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨mode,ts,p,toks,parsed,result⟩ := ok
  exact ⟨mode,ts,p,toks,parsed,check_iff.mpr result⟩

theorem no_strict (src) : ¬Pass true src := fun h => nomatch h.1

theorem Pass.argument {strict src} (h : Pass strict src) :
    ∃ ts p raw, LexedWith lex strict src ts ∧ source ts = some raw ∧ Linked raw p ∧
      Observed p := by
  obtain ⟨_,_,_,lexed,ok,obs⟩ := h
  obtain ⟨_,found,link⟩ := linked ok
  exact ⟨_,_,_,lexed,found,link,obs⟩

end JsProof.Test262.AnnexConflict
