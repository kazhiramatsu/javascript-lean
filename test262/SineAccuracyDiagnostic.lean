namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens := sineAccuracy% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : SineAccuracy.lex body = .ok proposal := by kernel_rfl
theorem parse : SineAccuracy.matchesScript proposal = true := by kernel_rfl
theorem diagnostic : ∀ strict, SineAccuracy.Diagnostic strict (script strict raw) :=
  SineAccuracy.classify bind comment lex parse

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
