namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × Uint8Guard.Program :=
  uint8Guard% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Uint8Guard.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : Uint8Guard.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Uint8Guard.approved .constructor proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Uint8Guard.Pass .constructor strict (script strict raw) :=
  Uint8Guard.verified bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w Uint8Guard.lex Uint8Guard.parse strict (script strict raw)
      (fun p => p.profile = .constructor ∧ Uint8GuardFile.Evidence p) :=
  fun strict _ w =>
    (Uint8GuardFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
