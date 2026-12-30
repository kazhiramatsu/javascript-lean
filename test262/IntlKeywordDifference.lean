namespace Case0

-- Prove the complete Script independently of the host failure.

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlKeyword.Tokens × IntlKeyword.Program :=
  intlKeywordSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlKeyword.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlKeyword.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlKeyword.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlKeyword.Pass strict (script strict raw) :=
  IntlKeyword.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
