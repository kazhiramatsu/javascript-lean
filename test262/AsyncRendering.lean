namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncRendering.Tokens × AsyncRendering.Program :=
  asyncRenderingSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncRendering.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncRendering.parse proposal.1 = some proposal.2 := by kernel_rfl

theorem diagnostic : ∀ strict, AsyncRendering.Diagnostic strict (script strict raw) :=
  AsyncRendering.diagnostic bind comment lex parse

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
