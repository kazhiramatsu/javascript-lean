namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlRoundInput.Tokens × IntlRoundInput.Program :=
  intlRoundInputSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlRoundInput.lexAll body = .ok proposal.1 :=
  intlRoundInputLex% "Case0.body"
theorem parse : IntlRoundInput.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlRoundInput.verify proposal.2 = true := intlRoundInputGroups% "Case0.body"
theorem proved : ∀ strict, IntlRoundInput.Pass strict (script strict raw) :=
  IntlRoundInput.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
