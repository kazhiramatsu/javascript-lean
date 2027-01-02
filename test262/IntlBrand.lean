namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlBrand.Tokens × IntlBrand.Program := intlBrandSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlBrand.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlBrand.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlBrand.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlBrand.Pass strict (script strict raw) :=
  IntlBrand.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      IntlBrand.lexAll IntlBrand.parse strict (script strict raw)
      (InvalidReceiver.Evidence strict) :=
  fun strict _ w => (InvalidReceiver.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
