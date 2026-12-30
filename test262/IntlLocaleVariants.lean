namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlLocaleVariants.Tokens × IntlLocaleVariants.Program :=
  intlLocaleVariantsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlLocaleVariants.lexAll body = .ok proposal.1 :=
  intlLocaleVariantsLex% "Case0.body"
theorem parse : IntlLocaleVariants.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlLocaleVariants.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlLocaleVariants.Pass false strict (script strict raw) :=
  IntlLocaleVariants.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
