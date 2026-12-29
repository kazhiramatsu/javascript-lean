namespace Case0

def header := include_str "Case0.header"
def proposal : MathSum.Certificate := mathSumCertificate% "Case0.body"
def body := proposal.body
def raw := header ++ body

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : MathSum.has proposal.items = true := by kernel_rfl
theorem proved : ∀ strict, MathSum.Pass strict (script strict raw) :=
  MathSum.verified proposal bind comment evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
