namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlCalendarChoice.Tokens × IntlCalendarChoice.Program :=
  intlCalendarChoiceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlCalendarChoice.lexAll body = .ok proposal.1 :=
  intlCalendarChoiceLex% "Case0.body"
theorem parse : IntlCalendarChoice.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlCalendarChoice.verify .edition proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, IntlCalendarChoice.Pass .edition strict (script strict raw) :=
  IntlCalendarChoice.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
