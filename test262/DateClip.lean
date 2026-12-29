namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × DateClip.Program := dateClipSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : DateClip.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : DateClip.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : DateClip.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, DateClip.Pass strict (script strict raw) :=
  DateClip.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
