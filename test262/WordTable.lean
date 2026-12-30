namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × WordTable.Entries :=
  wordTable% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : WordTable.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : WordTable.parse proposal.1 = some proposal.2.names := by kernel_rfl
theorem evaluated : WordTable.approved proposal.2.names = true := proposal.2.check
theorem proved : ∀ strict, WordTable.Pass strict (script strict raw) :=
  WordTable.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
