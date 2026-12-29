namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedInputCells.Tokens × TypedInputCells.Program :=
  typedInputCellsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedInputCells.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedInputCells.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedInputCells.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedInputCells.Pass strict (script strict raw) :=
  TypedInputCells.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
