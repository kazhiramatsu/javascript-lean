namespace Case0

def aux := include_str "tcoHelper.js"
def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × TemplateTail.Program :=
  templateTailStrict% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemplateTail.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : TemplateTail.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem harness : TemplateTail.helper aux = some TemplateTail.count := by kernel_rfl
theorem proved : TemplateTail.Pass aux (script true raw) :=
  TemplateTail.pass bind comment lex parse harness

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W), TemplateTail.Helper aux ∧
    Accepted JsProof.Flow.Linear.machine w TemplateTail.lex TemplateTail.parse true (script true raw)
      (fun p => ∀ ks, TemplateTailFile.Evidence p TemplateTail.count ks) :=
  fun _ w => (TemplateTailFile.file JsProof.Flow.Linear.machine w).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
