namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : OperatorTable.Tokens × OperatorTable.Program := operatorTablesSnapshot% "Case0.body"
def tokens := proposal.1
def program := proposal.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : OperatorTable.lexAll body = .ok tokens := by kernel_rfl
theorem parse : OperatorTable.parse tokens = some program := by kernel_rfl
theorem checked : OperatorTable.check program = true := by kernel_rfl
theorem proved : ∀ strict, OperatorTable.Pass strict (script strict raw) :=
  OperatorTable.pass bind comment lex parse checked

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
