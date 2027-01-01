namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × BufferLimit.Program :=
  bufferLimit% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : BufferLimit.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : BufferLimit.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : BufferLimit.check proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, BufferLimit.Diagnostic strict (script strict raw) :=
  BufferLimit.diagnostic bind comment lex parse evaluated

theorem composed : ∀ strict, BufferLimitComposition.Diagnostic strict (script strict raw) :=
  BufferLimitComposition.diagnostic bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#print axioms Case0.composed
#eval echo Case0.raw
