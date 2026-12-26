namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Source.Tokens × List Assignments.Statement := assignSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Assignments.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Assignments.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Assignments.check false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Assignments.Pass false strict (script strict raw) :=
  Assignments.pass false bind comment lex parse (by intro e; cases e) evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
