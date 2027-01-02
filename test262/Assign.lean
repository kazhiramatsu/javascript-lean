namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Source.Tokens × List Assignments.Statement := assignSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Assignments.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Assignments.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Assignments.check false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Assignments.Pass false strict (script strict raw) :=
  Assignments.pass false bind comment lex parse (by intro e; cases e) evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w Assignments.lexAll Assignments.parse strict (script strict raw)
      (AssignVM.Checked false) :=
  fun strict _ w =>
    (AssignVM.file (sys := JsProof.Flow.Linear.machine) (first := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
