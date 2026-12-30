namespace Case0

def header := include_str "Case0.header"
def checked : RegExpCaseProbe.Batch 0 := caseProbeSnapshot% "Case0"
def raw := header ++ checked.body
theorem comment : headerOK header = true := by kernel_rfl
theorem nonempty : checked.slices.isEmpty = false := by kernel_rfl
theorem proved : ∀ strict, RegExpCaseProbe.Pass strict (script strict raw) :=
  RegExpCaseProbe.pass checked comment nonempty

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
