namespace Case0

def header := include_str "Case0.header"
def notes : List StringCasePlane.Note := stringCasePlaneSnapshot% "Case0"
def body := StringCasePlane.source notes
def raw := header ++ body

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, StringCasePlane.Pass strict (script strict raw) :=
  StringCasePlane.pass (notes := notes) bind comment

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
