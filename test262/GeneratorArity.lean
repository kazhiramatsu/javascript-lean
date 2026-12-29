namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : GeneratorArity.Tokens × GeneratorArity.Program :=
  generatorAritySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GeneratorArity.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : GeneratorArity.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : GeneratorArity.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, GeneratorArity.Pass false strict (script strict raw) :=
  GeneratorArity.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
