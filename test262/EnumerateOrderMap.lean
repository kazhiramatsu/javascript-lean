namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Lex.Tokens × EnumerateOrderMap.Program := enumerateOrderMapSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : EnumerateOrderMap.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : EnumerateOrderMap.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : EnumerateOrderMap.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, EnumerateOrderMap.Pass strict (script strict raw) :=
  EnumerateOrderMap.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
