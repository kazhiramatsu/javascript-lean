namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AssignmentGlobal.Tokens × AssignmentGlobal.Program :=
  assignmentGlobalSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AssignmentGlobal.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AssignmentGlobal.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : AssignmentGlobal.Pass false (script false raw) :=
  AssignmentGlobal.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
