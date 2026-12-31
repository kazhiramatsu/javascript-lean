namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlDayPeriod.Tokens × IntlDayPeriod.Program :=
  intlDayPeriodSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlDayPeriod.lexAll body = .ok proposal.1 :=
  intlDayPeriodLex% "Case0.body"
theorem parse : IntlDayPeriod.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlDayPeriod.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlDayPeriod.Pass strict (script strict raw) :=
  IntlDayPeriod.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
