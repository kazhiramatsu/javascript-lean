namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem sections : StringLocaleUnicode.Section body := stringLocaleUnicodeSnapshot% "Case0.body"
theorem proved : ∀ strict, StringLocaleUnicode.Pass strict (script strict raw) :=
  StringLocaleUnicode.pass bind comment sections

theorem composed : ∀ strict, StringLocaleUnicode.LocaleFlow.Pass strict (script strict raw) :=
  fun mode => StringLocaleUnicode.LocaleFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
