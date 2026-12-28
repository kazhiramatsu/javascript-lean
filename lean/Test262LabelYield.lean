import Test262LabelValue

/-!
A top-level yield label is admitted only in the non-strict Script grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LabelYield
abbrev Program := LabelValue.Program
def lex := LabelValue.lex
def parse := LabelValue.parse "yield"
def check := LabelValue.check .yielding
def Observed := LabelValue.Observed .yielding

theorem check_iff {p} : check p = true ↔ Observed p := LabelValue.check_iff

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

theorem Pass.allowed {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ LabelValue.Allowed {strict} p := by
  obtain ⟨mode,ts,p,lexed,parsed,result⟩ := ok
  exact ⟨ts,p,lexed,parsed,result.2.2.1 strict mode⟩

end JsProof.Test262.LabelYield
