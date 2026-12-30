namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlLocaleDirection.Tokens × IntlLocaleDirection.Program :=
  intlLocaleDirectionSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlLocaleDirection.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlLocaleDirection.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlLocaleDirection.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlLocaleDirection.Pass false strict (script strict raw) :=
  IntlLocaleDirection.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
