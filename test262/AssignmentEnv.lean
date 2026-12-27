namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AssignmentEnv.Tokens × AssignmentEnv.Program :=
  assignmentEnvSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AssignmentEnv.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AssignmentEnv.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
def actual : JsProof.Objects.Value := OBSERVED_VALUE
def message : String := OBSERVED_MESSAGE

theorem diagnostic : AssignmentEnvCounter.check proposal.1 proposal.2 actual message = true := by
  kernel_rfl

theorem proved : AssignmentEnv.Pass false (script false raw) ∧
    AssignmentEnvCounter.Counterfactual (script false raw) actual message :=
  ⟨AssignmentEnv.pass bind comment lex parse evaluated,
   AssignmentEnvCounter.alternative bind comment lex parse evaluated diagnostic⟩

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
