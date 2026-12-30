namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlRelativePhrases.Tokens × IntlRelativePhrases.Program :=
  intlRelativePhrasesSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlRelativePhrases.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlRelativePhrases.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlRelativePhrases.verify proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, IntlRelativePhrases.Pass strict (script strict raw) :=
  IntlRelativePhrases.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
