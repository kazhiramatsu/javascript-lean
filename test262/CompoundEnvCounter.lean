namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : CompoundEnv.Tokens × CompoundEnv.Program :=
  compoundEnvSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : CompoundEnv.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : CompoundEnv.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
def actual : JsProof.Objects.Value := OBSERVED_VALUE
def message : String := OBSERVED_MESSAGE

theorem diagnostic : CompoundEnvCounter.check proposal.1 proposal.2 actual message = true := by
  kernel_rfl

theorem proved : CompoundEnv.Pass false (script false raw) ∧
    CompoundEnvCounter.Counterfactual (script false raw) actual message :=
  ⟨CompoundEnv.pass bind comment lex parse evaluated,
   CompoundEnvCounter.alternative bind comment lex parse evaluated diagnostic⟩

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
