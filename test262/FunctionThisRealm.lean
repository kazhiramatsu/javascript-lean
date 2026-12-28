namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × FunctionThis.Program := functionThisSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : FunctionThis.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : FunctionThis.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : FunctionThis.check true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, FunctionThis.Pass true strict (script strict raw) :=
  fun strict => FunctionThis.pass bind comment lex parse accepted strict (.inl rfl)

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
