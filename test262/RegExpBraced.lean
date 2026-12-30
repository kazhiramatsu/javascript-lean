namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def result : RegExpBraced.Certificate body := regExpBracedSnapshot% "Case0.body"

theorem bind : raw = header ++ body := regExpFragmentBind% "Case0"
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : RegExpBraced.check result.syntaxTree.rows = true := result.checked
theorem proved : ∀ strict, RegExpBraced.Pass strict (script strict raw) :=
  RegExpBraced.pass result.syntaxTree bind comment evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
