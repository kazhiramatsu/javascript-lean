namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Classes.DecimalKeys.Tokens × Classes.DecimalKeys.Program :=
  computedDecimalSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Classes.DecimalKeys.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Classes.DecimalKeys.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, Classes.DecimalKeys.Pass strict (script strict raw) :=
  Classes.DecimalKeys.pass bind comment lex parse evaluated

theorem composed : ∀ strict, Classes.DecimalFlow.Pass strict (script strict raw) :=
  fun mode => Classes.DecimalFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
