namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlTemporalEra.Tokens × IntlTemporalEra.Program :=
  intlTemporalEraSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlTemporalEra.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlTemporalEra.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlTemporalEraDifference.verifyFor true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlTemporalEraDifference.Certified true strict (script strict raw) :=
  IntlTemporalEraDifference.passFor bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
