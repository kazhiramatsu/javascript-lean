namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalConstructorInfinity.Certificate body :=
  constructorInfinitySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, TemporalConstructorInfinity.Pass strict (script strict raw) :=
  TemporalConstructorInfinity.pass proposal bind comment

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
