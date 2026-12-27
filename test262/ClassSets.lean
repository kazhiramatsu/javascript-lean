namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def program : ClassSets.Program := classSetSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem spelled : body = program.source := by kernel_rfl
theorem passed : program.check = true := by kernel_rfl
theorem proved : ∀ strict, ClassSets.Pass strict (script strict raw) :=
  ClassSets.pass bind comment spelled passed
end Case0
#print axioms Case0.proved
#eval echo Case0.raw
