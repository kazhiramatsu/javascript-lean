namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlTemporalLimit.Tokens × IntlTemporalLimit.Program :=
  intlTemporalLimitDifferenceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlTemporalLimit.lexAll body = .ok proposal.1 :=
  intlTemporalLimitDifferenceLex% "Case0.body"
theorem parse : IntlTemporalLimit.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlTemporalLimit.verify proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, IntlTemporalLimit.Pass strict (script strict raw) :=
  IntlTemporalLimit.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
