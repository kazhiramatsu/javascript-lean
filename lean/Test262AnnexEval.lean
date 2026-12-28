import Test262AnnexEvalRead

/-!
Annex B.3.2.3 eval publication. Only ordinary non-strict Scripts with the original eval intrinsic, pristine globals and host permission for the authenticated source are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEval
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

theorem Pass.argument {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ outer ts = some p.script ∧
      Decoded p.script.argument p.body ∧ (legacy p.body).isEmpty = false ∧
      ∃ z, Execution p z ∧ z.1.getD .undef = .undef ∧ z.2.checked = total p ∧
         0 < z.2.checked := by
  obtain ⟨_,_,_,lexed,parsedOK,runs⟩ := ok
  obtain ⟨a,b,c⟩ := parsed parsedOK
  exact ⟨_,_,lexed,a,b,c,runs⟩

end JsProof.Test262.AnnexEval
