namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlCase.Tokens × IntlCase.Program :=
  intlCaseSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlCase.lexAll body = .ok proposal.1 :=
  intlCaseLex% "Case0.body"
theorem parse : IntlCase.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlCase.verify proposal.2 = true :=
  intlCaseRows% "Case0.body"
theorem proved : ∀ strict, IntlCase.Pass strict (script strict raw) :=
  IntlCase.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
