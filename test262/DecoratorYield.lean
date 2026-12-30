namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × DecoratorGroups.Program :=
  decoratorGroups% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : DecoratorGroups.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : DecoratorGroups.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : DecoratorGroups.approved .yieldCase proposal.2 = true := by kernel_rfl
theorem diagnostic : DecoratorGroups.Pass .yieldCase false (script false raw) :=
  DecoratorGroups.verified bind comment lex parse evaluated false

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
