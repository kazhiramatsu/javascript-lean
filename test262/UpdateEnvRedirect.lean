namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : UpdateEnv.Tokens × UpdateEnv.Program :=
  updateEnvSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : UpdateEnv.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : UpdateEnv.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
def actual : JsProof.Objects.Value := OBSERVED_VALUE
def message : String := OBSERVED_MESSAGE

theorem diagnostic : UpdateEnvRedirect.check proposal.1 proposal.2 actual message = true := by
  kernel_rfl

theorem proved : UpdateEnv.Pass false (script false raw) ∧
    UpdateEnvRedirect.Counterfactual (script false raw) actual message :=
  ⟨UpdateEnv.pass bind comment lex parse evaluated,
   UpdateEnvRedirect.alternative bind comment lex parse evaluated diagnostic⟩

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
