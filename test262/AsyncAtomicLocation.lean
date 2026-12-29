namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AsyncAtomicLocation.Program :=
  asyncAtomicLocation% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncAtomicLocation.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncAtomicLocation.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncAtomicLocation.check proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, AsyncAtomicLocation.Pass strict (script strict raw) :=
  AsyncAtomicLocation.pass_both bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
