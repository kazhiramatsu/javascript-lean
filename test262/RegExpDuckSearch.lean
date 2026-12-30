namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def result : RegExpDuckSearch.Certificate body := regExpDuckSearchSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : RegExpDuckSearch.check result.syntaxTree.program = true := result.checked
theorem proved : ∀ strict, RegExpDuckSearch.Pass strict (script strict raw) :=
  RegExpDuckSearch.pass result.syntaxTree bind comment evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
