import FlowTryScopeFile
import Test262TryScopeEval

/-!
The dynamic profile is limited to sloppy scripts. The complete inner
source and caller destination can be recovered from the same run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryScopeEvalComposition
open TryScopeEval (lex parse check)
open TryScopeComposition (Observed observed_iff)
variable {p : TryScope.Program}

theorem check_iff : check p = true ↔ Observed p :=
  TryScopeEval.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryScopeEval.Pass strict src := by
  constructor
  · rintro ⟨m,ts,p,input,parsed,run⟩; exact ⟨m,ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨m,ts,p,input,parsed,run⟩; exact ⟨m,ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  TryScopeEval.replay (pass_iff.mp ok)

theorem no_strict (src) : ¬ Pass true src := fun h => nomatch h.1

theorem inner {strict src} (ok : Pass strict src) :
    ∃ ts p code x, LexedWith lex strict src ts ∧ parse ts = some p ∧
      p.pattern.code = some code ∧ p.thrown = .items [] ∧
      ScopeEval.Performed false [["_"]] code ⟨⟨"x",some x⟩,.caller⟩ :=
  TryScopeEval.inner (pass_iff.mp ok)

end JsProof.Test262.TryScopeEvalComposition
