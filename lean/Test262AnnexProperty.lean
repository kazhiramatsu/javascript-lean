import Test262AnnexPropertyResult

/-!
NoStrict eval and global property checks with an exact destructive helper sequence.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexProperty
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
    ∃ ts p s t u out, LexedWith lex strict src ts ∧ Linked ts p ∧ Steps p s t u out ∧
      Snapshots p.input.initial s t u out ∧
      p.body.expected.value = p.input.initial.value ∧
      p.input.last.map AnnexEval.Literal.value =
        (if p.input.initial.prior then some (GeneratorMeta.str "function") else none) := by
  obtain ⟨_,_,_,lexed,ok,s,t,u,out,steps⟩ := h
  exact ⟨_,_,s,t,u,out,lexed,linked ok,steps,steps.result⟩

end JsProof.Test262.AnnexProperty
