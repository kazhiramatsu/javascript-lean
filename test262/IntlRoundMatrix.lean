namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlRoundMatrix.Tokens × IntlRoundMatrix.Program :=
  intlRoundMatrixSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlRoundMatrix.lexAll body = .ok proposal.1 :=
  intlRoundInputLex% "Case0.body"
theorem parse : IntlRoundMatrix.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlRoundMatrix.verify proposal.2 = true := intlRoundMatrixGroups% "Case0.body"
theorem proved : ∀ strict, IntlRoundMatrix.Pass strict (script strict raw) :=
  IntlRoundMatrix.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
