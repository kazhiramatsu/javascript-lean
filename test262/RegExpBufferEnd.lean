namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem sections : RegExpBufferTable.Entire .stop body := regExpBufferEndSnapshot% "Case0.body"
theorem proved : ∀ strict, RegExpBufferTable.Pass .stop strict (script strict raw) :=
  RegExpBufferTable.pass bind comment sections

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
