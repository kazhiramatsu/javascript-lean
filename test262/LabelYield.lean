namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : LabelValue.Tokens × LabelYield.Program :=
  labelYield% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : LabelYield.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : LabelYield.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : LabelYield.check proposal.2 = true := by kernel_rfl
theorem proved : LabelYield.Pass false (script false raw) :=
  LabelYield.pass_sloppy bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W), Accepted JsProof.Flow.Linear.machine w LabelYield.lex LabelYield.parse
    false (script false raw) (ScriptLabel.Evidence .yielding) :=
  fun _ w => ((ScriptLabelFile.yielding JsProof.Flow.Linear.machine w).mp proved).2

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
