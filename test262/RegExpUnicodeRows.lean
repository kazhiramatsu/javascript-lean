namespace Case0

def header := include_str "Case0.header"
def checked : RegExpUnicodeRows.Snapshot := unicodeRowsSnapshot% "Case0"
def raw := header ++ checked.body
theorem comment : headerOK header = true := by kernel_rfl
theorem parsed : RegExpUnicodeRows.parse checked.tokens = some checked.result.program := by kernel_rfl
theorem proved : ∀ strict, RegExpUnicodeRows.Pass strict (script strict raw) :=
  RegExpUnicodeRows.pass checked comment parsed

theorem composed : ∀ strict, RegExpUnicodeRows.GroupFlow.Pass strict (script strict raw) :=
  fun mode => RegExpUnicodeRows.GroupFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
