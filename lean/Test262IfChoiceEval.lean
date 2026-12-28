import Test262IfChoice

/-!
Direct eval is admitted only by the separate Boolean Script profile. The argument must parse completely and the observation contains exactly one new eval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IfChoiceEval
open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take textToken)
abbrev Program := Values.Text
def lex := IfChoice.lex

def parse (ts : Tokens) : Option Program := do
  let (code,tail) ← textToken (← take [.word "if",.lp,.word "eval",.lp] ts)
  let tail ← take [.rp,.rp,.lc,.rc,.word "else",.lc] tail
  let [] ← take [.rc] (← IfChoice.failure false tail) | none
  pure code

def stmt (code : Program) : IfChoice.Stmt :=
  .branch (.direct code) (.simple .empty) (.simple .fail)

def check (code : Program) : Bool :=
  IfChoice.check (stmt code) && decide (IfChoice.inner code = some true)

def Observed (code : Program) : Prop :=
  IfChoice.Observed (stmt code) ∧ IfChoice.inner code = some true

theorem check_iff {p} : check p = true ↔ Observed p := by
  unfold check Observed
  rw [Bool.and_eq_true,IfChoice.check_iff,decide_eq_true_eq]

theorem once {p} (ok : Observed p) (s : IfChoice.Store) :
    IfChoice.compile (stmt p) none s = some (.normal (some .undef),
      {IfChoice.enter s with evals := (p,true)::s.evals}) := by
  have hit : IfChoice.Expr.eval none (.direct p) (IfChoice.enter s) =
      some (.ok (GeneratorMeta.flag true),{IfChoice.enter s with evals := (p,true)::s.evals}) := by
    rw [IfChoice.Expr.eval,ok.2]
    rfl
  exact TryFlow.selected_empty hit rfl rfl

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,result⟩ := ok
  exact ⟨ts,p,lexed,parsed,check_iff.mpr result⟩

end JsProof.Test262.IfChoiceEval
