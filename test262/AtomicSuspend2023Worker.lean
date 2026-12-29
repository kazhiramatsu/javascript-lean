namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AtomicSuspend.Program :=
  atomicSuspend2023Worker% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AtomicSuspend.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AtomicSuspend.parse true proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AtomicSuspend.check true proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, AtomicSuspend.Diagnostic2023 true strict (script strict raw) :=
  AtomicSuspend.pass_both true bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
