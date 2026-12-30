namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlCollatorIgnored.Tokens × IntlCollatorIgnored.Program :=
  intlCollatorIgnoredSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlCollatorIgnored.lexAll body = .ok proposal.1 :=
  intlCollatorIgnoredLex% "Case0.body"
theorem parse : IntlCollatorIgnored.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlCollatorIgnored.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlCollatorIgnored.Pass strict (script strict raw) :=
  IntlCollatorIgnored.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
