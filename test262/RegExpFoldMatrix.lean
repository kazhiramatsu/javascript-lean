namespace Case0

def header := include_str "Case0.header"
def checked : RegExpFoldMatrix.Snapshot := regExpFoldMatrix% "Case0"
def raw := header ++ checked.source
theorem comment : headerOK header = true := by kernel_rfl
theorem tested : checked.check = true := by kernel_rfl
theorem proved : ∀ strict, RegExpFoldMatrix.Pass strict (script strict raw) :=
  RegExpFoldMatrix.pass (s := checked) rfl comment tested

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
