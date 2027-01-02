import FlowIfChoiceFile
import Test262IfChoiceEval

/-!
A direct-eval condition accepts just one Boolean token and no trailing
source. Its trace records the caller's exact string, the Boolean
result, and a single new test before executing the selected branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IfChoiceEvalComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open IfChoice (Store)
open IfChoiceEval (stmt lex parse check)
variable {p : IfChoiceEval.Program}

def Observed (code : IfChoiceEval.Program) : Prop :=
  IfChoiceComposition.Observed (stmt code) ∧ IfChoice.inner code = some true

theorem observed_iff : Observed p ↔ IfChoiceEval.Observed p := by
  rw [Observed,IfChoiceEval.Observed,IfChoiceComposition.observed_iff]

theorem check_iff : check p = true ↔ Observed p := IfChoiceEval.check_iff.trans observed_iff.symm

theorem scanned (ok : Observed p) :
    ∃ ts, Runtime.Lex.Scanned false false (ScopeEval.Inner.code p) ts ∧
      AsyncFromSync.booleanToken ts = some (true,[]) :=
  (IfChoice.inner_scanned ok.2).2.2

theorem once (ok : Observed p) (s : Store) :
    Trace (IfChoiceComposition.build (stmt p) none) s (.normal (some .undef))
      {IfChoice.enter s with evals := (p,true)::s.evals} :=
  IfChoiceComposition.build_iff.mpr (IfChoiceEval.once (observed_iff.mp ok) s)

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ IfChoiceEval.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  IfChoiceEval.replay (pass_iff.mp ok)

end JsProof.Test262.IfChoiceEvalComposition
