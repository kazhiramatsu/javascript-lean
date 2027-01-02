namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × EvalResult.Program :=
  evalResult% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : EvalResult.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : EvalResult.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : EvalResult.both proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, EvalResult.Pass strict (script strict raw) :=
  EvalResult.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, EvalResultComposition.Pass strict (script strict raw) :=
  fun mode => EvalResultComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
