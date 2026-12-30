namespace Case0

def header := include_str "Case0.header"
def checked : RegExpFoldClass.Snapshot := foldClassSnapshot% "Case0"
def raw := header ++ checked.body
theorem comment : headerOK header = true := by kernel_rfl
theorem parsed : RegExpFoldClass.parse checked.tokens = some checked.result.program := by kernel_rfl
theorem proved : ∀ strict, RegExpFoldClass.Pass strict (script strict raw) :=
  RegExpFoldClass.pass checked comment parsed

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
