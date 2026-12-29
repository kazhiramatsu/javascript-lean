namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Values.Source.Tokens × DateInstantProperty.Program := dateInstantPropertySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : DateInstantProperty.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : DateInstantProperty.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : DateInstantProperty.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, DateInstantProperty.Pass strict (script strict raw) :=
  DateInstantProperty.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
