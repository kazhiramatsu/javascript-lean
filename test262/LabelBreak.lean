namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × LabelBreak.Program :=
  labelBreak% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : LabelBreak.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : LabelBreak.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : LabelBreak.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, LabelBreak.Pass strict (script strict raw) :=
  LabelBreak.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w LabelBreak.lex LabelBreak.parse strict (script strict raw)
      ScriptBreakFile.Evidence :=
  fun strict _ w =>
    (ScriptBreakFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
