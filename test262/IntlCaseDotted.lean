namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlCaseDotted.Tokens × IntlCaseDotted.Program :=
  intlCaseDottedSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlCaseDotted.lexAll body = .ok proposal.1 :=
  intlCaseDottedLex% "Case0.body"
theorem parse : IntlCaseDotted.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlCaseDotted.verify proposal.2 = true :=
  intlCaseDottedRows% "Case0.body"
theorem proved : ∀ strict, IntlCaseDotted.Pass strict (script strict raw) :=
  IntlCaseDotted.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
