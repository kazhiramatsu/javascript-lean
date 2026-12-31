namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlTemporalWeekday.Tokens × IntlTemporalWeekday.Program :=
  intlTemporalWeekdayDifferenceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlTemporalWeekday.lexAll body = .ok proposal.1 :=
  intlTemporalWeekdayDifferenceLex% "Case0.body"
theorem parse : IntlTemporalWeekday.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlTemporalWeekday.verify proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, IntlTemporalWeekday.Pass strict (script strict raw) :=
  IntlTemporalWeekday.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
