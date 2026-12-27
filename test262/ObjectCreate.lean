namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ObjectCreate.Tokens × ObjectCreate.Program :=
  objectCreateSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ObjectCreate.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ObjectCreate.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, ObjectCreate.Pass strict (script strict raw) :=
  ObjectCreate.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
