namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def result : RegExpReplaceTrace.Certificate body := regExpReplaceTraceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := regExpReplaceTraceBind% "Case0"
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : RegExpReplaceTrace.check result.syntaxTree.rows = true := result.checked
theorem proved : ∀ strict, RegExpReplaceTrace.Pass strict (script strict raw) :=
  RegExpReplaceTrace.pass result.syntaxTree bind comment evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
