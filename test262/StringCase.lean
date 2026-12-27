namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem sections : StringCase.Section body := stringCaseProof% "Case0.body"
theorem proved : ∀ strict, StringCase.Pass strict (script strict raw) :=
  StringCase.pass bind comment sections

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
