namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalEraValidation.Snapshot body := temporalEraValidationSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, TemporalEraValidation.Certified strict (script strict raw) :=
  TemporalEraValidation.certify proposal bind comment

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
