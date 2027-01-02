namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlSurface.Tokens × IntlSurface.Program := intlSurfaceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlSurface.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlSurface.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlSurface.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlSurface.Pass strict (script strict raw) :=
  IntlSurface.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      IntlSurface.lexAll IntlSurface.parse strict (script strict raw)
      SlotTest.International.Verified :=
  fun strict _ w => (SlotTest.International.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
