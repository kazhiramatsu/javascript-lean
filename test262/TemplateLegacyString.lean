namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def program : TemplateLegacyString.Program := templateLegacyStringSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem parsed : TemplateLegacyString.read body = some program := by kernel_rfl
theorem evaluated : TemplateLegacyString.check program = true := by kernel_rfl
theorem proved : TemplateLegacyString.Pass false (script false raw) :=
  TemplateLegacyString.pass_sloppy bind comment parsed evaluated
theorem forbidden : StringLegacy.decode true program.digits = none :=
  (TemplateLegacyString.verified evaluated).strictError

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
