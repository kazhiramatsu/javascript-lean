namespace Case0

def header := include_str "Case0.header"
def checked : StringCasePoint.Piece := stringCasePointSnapshot% "Case0"
def body := checked.source
def raw := header ++ body

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem count : checked.count = 564 := by kernel_rfl
theorem proved : ∀ strict, StringCasePoint.Pass strict (script strict raw) :=
  StringCasePoint.pass (part := checked) bind comment (by rw [count]; decide)

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
