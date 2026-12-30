namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def result : StringReplaceMatrix.Certificate body := stringReplaceMatrixSnapshot% "Case0.body"

theorem bind : raw = header ++ body := stringReplaceMatrixBind% "Case0"
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : StringReplaceMatrix.check result.syntaxTree.rows = true := result.checked
theorem proved : ∀ strict, StringReplaceMatrix.Pass strict (script strict raw) :=
  StringReplaceMatrix.pass result.syntaxTree bind comment evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
