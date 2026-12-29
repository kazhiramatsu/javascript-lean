namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × NumericMixed.Program :=
  numericMixed% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : NumericMixed.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : NumericMixed.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem ready : NumericMixed.ready proposal.2 = true := by kernel_rfl
theorem part2 : NumericMixed.part proposal.2 2 = true := by kernel_rfl
theorem part7 : NumericMixed.part proposal.2 7 = true := by kernel_rfl
theorem part12 : NumericMixed.part proposal.2 12 = true := by kernel_rfl
theorem part17 : NumericMixed.part proposal.2 17 = true := by kernel_rfl
theorem part22 : NumericMixed.part proposal.2 22 = true := by kernel_rfl
theorem part27 : NumericMixed.part proposal.2 27 = true := by kernel_rfl
theorem part32 : NumericMixed.part proposal.2 32 = true := by kernel_rfl
theorem evaluated : NumericMixed.approved proposal.2 = true :=
  NumericMixed.assembled ready part2 part7 part12 part17 part22 part27 part32
theorem diagnostic : ∀ strict, NumericMixed.Pass strict (script strict raw) :=
  NumericMixed.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
