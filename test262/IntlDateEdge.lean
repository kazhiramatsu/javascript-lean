namespace Case0


def helper := include_str "dateConstants.js"
def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlDateEdge.Tokens × IntlDateEdge.Program :=
  intlDateEdgeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlDateEdge.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlDateEdge.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlDateEdge.verify proposal.2 = true := by kernel_rfl
theorem declarations : DateConstants.check helper = true := by kernel_rfl
theorem proved : ∀ strict, IntlDateEdge.Pass helper strict (script strict raw) :=
  IntlDateEdge.passBoth bind comment lex parse evaluated declarations

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
