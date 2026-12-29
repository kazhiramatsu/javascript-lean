namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × ThrowerIntrinsic.Program := throwerIntrinsicSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ThrowerIntrinsic.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ThrowerIntrinsic.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : ThrowerIntrinsic.check .both HELPERS proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ThrowerIntrinsic.Pass HELPERS strict (script strict raw) :=
  ThrowerIntrinsic.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
