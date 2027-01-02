namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × Uint8Immutable.Program :=
  uint8Immutable% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Uint8Immutable.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : Uint8Immutable.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Uint8Immutable.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Uint8Immutable.Pass strict (script strict raw) :=
  Uint8Immutable.verified bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w Uint8Immutable.lex Uint8Immutable.parse strict (script strict raw)
      ImmutableUint8File.Evidence :=
  fun strict _ w =>
    (ImmutableUint8File.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
