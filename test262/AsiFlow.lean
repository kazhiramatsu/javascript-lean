namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Asi.Tokens × Asi.Stmt := asiSnapshot% "Case0.body"
def report : Asi.Report := EXPECT_ASI_REPORT

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Asi.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Asi.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem measured : Asi.matchesReport report proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Asi.Reported report strict (script strict raw) :=
  Asi.reports bind comment lex parse measured

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, AsiMachine.Script report strict (script strict raw) ∧
    AsiMachine.Checked report strict (script strict raw) :=
  fun strict => ⟨AsiMachine.file.mp (proved strict),
    AsiMachine.checked (lexedWith _ bind comment lex strict) parse measured⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
