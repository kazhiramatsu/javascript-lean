import FlowSwitchScopeFile
import Test262SwitchScopeEval

/-!
Direct eval is accepted in the dedicated noStrict profile. A first
discriminant eval has a caller-scope declaration and the trace retains
every later eval source and every successful observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SwitchScopeEvalComposition
open SwitchScopeEval (lex parse check)
open SwitchScopeComposition (Observed observed_iff execute execute_iff)
open AnnexEvalComposition (Trace)
variable {p : SwitchScope.Program}

theorem check_iff : check p = true ↔ Observed p :=
  SwitchScopeEval.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ SwitchScopeEval.Pass strict src := by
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
  SwitchScopeEval.replay (pass_iff.mp ok)

theorem no_strict (src) : ¬ Pass true src := fun h => nomatch h.1

theorem inner {mode src} (ok : Pass mode src) :
    ∃ ts p text v name last cs rest, LexedWith lex mode src ts ∧ parse ts = some p ∧
      p.actions = .enter ⟨false,.save (some text) name last,cs⟩::rest ∧
      ScopeEval.Performed false [] text ⟨⟨"x",some v⟩,.caller⟩ ∧
      ∃ t, Trace (execute p) {outer := .undef} .undef t ∧
        SwitchScope.complete p t = true ∧ SwitchScope.Accurate t := by
  obtain ⟨ts,p,text,v,name,last,cs,rest,bound,parsed,first,site,t,run,complete,accurate⟩ :=
    SwitchScopeEval.inner (pass_iff.mp ok)
  exact ⟨ts,p,text,v,name,last,cs,rest,bound,parsed,first,site,t,
    execute_iff.mpr run,complete,accurate⟩

end JsProof.Test262.SwitchScopeEvalComposition
