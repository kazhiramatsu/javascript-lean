namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def program := StringReplaceMath.focus

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem parse : StringReplaceMath.parse body = some program := by kernel_rfl
theorem evaluated : StringReplaceMath.check program = true := by kernel_rfl
theorem diagnostic : ∀ strict, StringReplaceMath.Mismatch strict (script strict raw) :=
  StringReplaceMath.mismatch bind comment parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
