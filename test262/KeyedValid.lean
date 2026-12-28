namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : List KeyedValid.Segments.Certified := keyedValidSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem source : body = KeyedValid.Segments.join
    (proposal.map KeyedValid.Segments.Certified.raw) := by kernel_rfl
theorem evaluated : KeyedValid.Segments.check [] false
    (proposal.map KeyedValid.Segments.Certified.item) = true := by kernel_rfl
theorem proved : ∀ strict, KeyedValid.Segments.Pass strict (script strict raw) :=
  KeyedValid.Segments.passBoth (pieces := proposal) bind comment source evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
