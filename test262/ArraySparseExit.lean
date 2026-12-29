namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArraySparseExit.Tokens × ArraySparseExit.Program :=
  arraySparseExitSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArraySparseExit.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArraySparseExit.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArraySparseExit.verify proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, ArraySparseExit.Pass strict (script strict raw) :=
  ArraySparseExit.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
