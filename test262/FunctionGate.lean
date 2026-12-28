namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × FunctionGate.Program := functionGateSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : FunctionGate.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : FunctionGate.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : FunctionGate.check FORWARD_DYNAMIC proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, FunctionGate.Pass FORWARD_DYNAMIC strict (script strict raw) :=
  FunctionGate.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
