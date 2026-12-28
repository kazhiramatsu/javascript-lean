import Test262TryScopeEvalProof

/-!
This profile requires exactly one non-strict direct eval in the omitted-element default. Its inner source is independently parsed and yields a proved caller-scope var declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryScopeEval
abbrev lex := TryScope.lex
abbrev Program := TryScope.Program
def parse := TryScope.parseWith true
abbrev check := TryScope.check
abbrev Observed := TryScope.Observed

theorem check_iff {p : Program} : check p = true ↔ Observed p :=
  TryScope.check_iff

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

theorem inner {strict src} (ok : Pass strict src) :
    ∃ ts p code x, LexedWith lex strict src ts ∧ parse ts = some p ∧
      p.pattern.code = some code ∧ p.thrown = .items [] ∧
      ScopeEval.Performed false [["_"]] code ⟨⟨"x",some x⟩,.caller⟩ := by
  obtain ⟨_,ts,p,bound,parsed,ran⟩ := ok
  obtain ⟨_,exec,_⟩ := ran
  have dyn := TryScope.profile parsed
  cases eq : p.pattern.code with
  | none => rw [eq] at dyn;cases dyn
  | some code =>
    obtain ⟨items,x,inner⟩ := TryScope.dynamic_catch exec eq
    exact ⟨ts,p,code,x,bound,parsed,eq,items,inner⟩

end JsProof.Test262.TryScopeEval
