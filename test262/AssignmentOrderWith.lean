namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AssignmentOrder.Tokens × AssignmentOrder.Program :=
  assignmentOrderWithSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AssignmentOrder.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AssignmentOrder.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.withScope = true := by kernel_rfl
theorem proved : AssignmentOrder.Pass false (script false raw) :=
  AssignmentOrder.passWith bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
