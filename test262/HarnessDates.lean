namespace Case0

def helper := include_str "dateConstants.js"
def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × HarnessDates.Program :=
  harnessDates% "Case0.body"

theorem declared : DateConstants.check helper = true := by kernel_rfl
theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : HarnessDates.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : HarnessDates.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : HarnessDates.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, HarnessDates.Pass helper strict (script strict raw) :=
  HarnessDates.verified declared bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
