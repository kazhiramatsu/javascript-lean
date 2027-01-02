namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × Uint8Limit.Program :=
  uint8Limit% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Uint8Limit.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : Uint8Limit.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Uint8Limit.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Uint8Limit.Pass strict (script strict raw) :=
  Uint8Limit.verified bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w Uint8Limit.lex Uint8Limit.parse strict (script strict raw)
      Uint8LimitFile.Evidence :=
  fun strict _ w =>
    (Uint8LimitFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
