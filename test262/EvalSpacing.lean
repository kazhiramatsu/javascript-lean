namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : EvalSpacing.Tokens × EvalSpacing.Program :=
  evalSpacing% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : EvalSpacing.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : EvalSpacing.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : EvalSpacing.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, EvalSpacing.Pass strict (script strict raw) :=
  EvalSpacing.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, EvalSpacingComposition.Pass strict (script strict raw) :=
  fun mode => EvalSpacingComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
