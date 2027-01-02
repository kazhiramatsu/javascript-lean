namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × EvalGlobal.Program :=
  evalGlobalMulti% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : EvalGlobal.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : EvalGlobal.read false .both proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : EvalGlobal.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, EvalGlobal.Pass false .both strict (script strict raw) :=
  EvalGlobal.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, EvalGlobalComposition.Pass false .both strict (script strict raw) :=
  fun mode => EvalGlobalComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
