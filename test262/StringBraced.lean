namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def result : StringBraced.Certificate body := stringBracedSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : StringBraced.check result.syntaxTree.rows = true := result.checked
theorem proved : ∀ strict, StringBraced.Pass strict (script strict raw) :=
  StringBraced.pass result.syntaxTree bind comment evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
