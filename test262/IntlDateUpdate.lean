namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlDateUpdate.Tokens × IntlDateUpdate.Program :=
  intlDateUpdateSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlDateUpdate.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlDateUpdate.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlDateUpdate.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlDateUpdate.Pass strict (script strict raw) :=
  IntlDateUpdate.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
