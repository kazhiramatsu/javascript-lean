namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def tokens := (ShadowCatalogue.lex body).toOption.getD []
def proposal : ShadowCatalogue.Program :=
  shadowCatalogue% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ShadowCatalogue.lex body = .ok tokens := by kernel_rfl
theorem parse : ShadowCatalogue.parse tokens = some proposal := by kernel_rfl
theorem evaluated : ShadowCatalogue.approved true proposal = true := by kernel_rfl
theorem proved : ∀ strict, ShadowCatalogue.Pass true strict (script strict raw) :=
  ShadowCatalogue.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
