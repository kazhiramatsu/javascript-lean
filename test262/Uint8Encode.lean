namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × Uint8Encode.Program :=
  uint8Encode% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Uint8Encode.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : Uint8Encode.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Uint8Encode.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Uint8Encode.Pass strict (script strict raw) :=
  Uint8Encode.verified bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w Uint8Encode.lex Uint8Encode.parse strict (script strict raw)
      Uint8EncodeFile.Evidence :=
  fun strict _ w =>
    (Uint8EncodeFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
