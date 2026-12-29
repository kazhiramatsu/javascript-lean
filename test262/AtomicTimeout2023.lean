namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AtomicTimeout.Program :=
  atomicTimeout2023% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AtomicTimeout.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AtomicTimeout.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AtomicTimeout.check proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, AtomicTimeout.Diagnostic2023 strict (script strict raw) :=
  AtomicTimeout.pass_both bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
