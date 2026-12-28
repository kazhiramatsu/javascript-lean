namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ChainMember.Program :=
  chainMember% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ChainMember.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ChainMember.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ChainMember.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ChainMember.Pass strict (script strict raw) :=
  ChainMember.pass_both bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
