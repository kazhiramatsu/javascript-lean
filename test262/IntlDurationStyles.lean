namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlDurationStyles.Tokens × IntlDurationStyles.Program :=
  intlDurationStylesSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlDurationStyles.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlDurationStyles.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlDurationStyles.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlDurationStyles.Pass false strict (script strict raw) :=
  IntlDurationStyles.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
