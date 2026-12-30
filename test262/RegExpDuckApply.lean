namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def result : RegExpDuckApply.Certificate body := regExpDuckApplySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : RegExpDuckApply.check result.syntaxTree.program = true := result.checked
theorem proved : ∀ strict, RegExpDuckApply.Pass strict (script strict raw) :=
  RegExpDuckApply.pass result.syntaxTree bind comment evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
