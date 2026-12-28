import Test262SwitchScopeEvalProof

/-!
The first discriminant must execute direct eval. A successful proof supplies the actual inner string, parsed declaration, caller site and the entire validated run. Only noStrict is supported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SwitchScopeEval
def lex := SwitchScope.lex
abbrev Program := SwitchScope.Program
def parse := SwitchScope.parseWith true
def check := SwitchScope.check
def Observed := SwitchScope.Observed

theorem check_iff {p} : check p = true ↔ Observed p := SwitchScope.check_iff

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

theorem inner {mode src} (ok : Pass mode src) :
    ∃ ts p text v name last cs rest, LexedWith lex mode src ts ∧ parse ts = some p ∧
      p.actions = .enter ⟨false,.save (some text) name last,cs⟩::rest ∧
      ScopeEval.Performed false [] text ⟨⟨"x",some v⟩,.caller⟩ ∧
      ∃ t, SwitchScope.Trace p.actions .undef p.mode.start .undef t ∧
        SwitchScope.complete p t = true ∧ SwitchScope.Accurate t := by
  obtain ⟨_,ts,p,bound,parsed,exec⟩ := ok
  have plan := SwitchScope.profile parsed
  obtain ⟨a,b,c,d,e,f,shape,inner⟩ := SwitchScope.initial_eval plan.2 exec
  obtain ⟨t,trace,clean,_⟩ := exec
  exact ⟨ts,p,a,b,c,d,e,f,bound,parsed,shape,inner,t,trace,clean,
    trace.accurate p.mode.start_accurate⟩

end JsProof.Test262.SwitchScopeEval
