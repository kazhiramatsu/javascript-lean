namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def result : RegExpInstanceStorage.Certificate body := regExpInstanceStorageSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : RegExpInstanceStorage.check result.syntaxTree.rows = true := result.checked
theorem proved : ∀ strict, RegExpInstanceStorage.Pass strict (script strict raw) :=
  RegExpInstanceStorage.pass result.syntaxTree bind comment evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
