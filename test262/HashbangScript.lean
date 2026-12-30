namespace Case0

def raw := include_str "Case0.raw"
def proposal : WhiteLex.Tokens × HashbangScript.Program :=
  hashbangScript% "Case0.raw"

theorem lex : HashbangScript.lex raw = .ok proposal.1 := by kernel_rfl
theorem parse : HashbangScript.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : HashbangScript.approved proposal.2 = true := by kernel_rfl
theorem proved : HashbangScript.Pass raw :=
  HashbangScript.verified lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
