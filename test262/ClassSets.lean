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
open JsProof.JSCert.Registered in
theorem composed : ∀ strict, ClassSetProbe.Script strict (script strict raw) :=
  fun strict => ClassSetProbe.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
