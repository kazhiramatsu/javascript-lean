import Test262EvalCellsChecks
import Test262Reflexivity

/-!
The mutable local eval cases are non-strict Scripts only. A complete Script produces a saved value, the eval completion, a checked call chain and a newly allocated ReferenceError with the expected prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalCells
def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ ∃ h, Witness p h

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


theorem Pass.effects {strict src} (ok : Pass strict src) :
    ∃ ts p s t u a v out c z h, LexedWith lex strict src ts ∧
      Read.script ts = some (p,[]) ∧ inner p.source = some p.body ∧
      Evidence p s t u a v out c z h ∧
      EvalResult.Performs engine true ⟨strict,true⟩ (.primitive (.text p.source))
        ⟨s,none⟩ (.normal v) out := by
  obtain ⟨rfl,ts,p,lexed,parsed,h,s,t,u,a,v,out,c,z,w⟩ := ok
  have arg := argument parsed
  exact ⟨ts,p,s,t,u,a,v,out,c,z,h,lexed,parse_iff.mp parsed,arg,w,
    .complete (directive := false) (body := p.body) (c := .normal v) rfl rfl
      (GeneratorMeta.repack arg rfl) (evaluate_iff.mpr ⟨t,u,a,v,rfl,w.steps⟩)⟩

end JsProof.Test262.EvalCells
