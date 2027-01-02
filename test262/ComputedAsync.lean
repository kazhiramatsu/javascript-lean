namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ComputedAsync.Tokens × ComputedAsync.Program :=
  computedAsync% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ComputedAsync.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ComputedAsync.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ComputedAsync.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ComputedAsync.Pass strict (script strict raw) :=
  ComputedAsync.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ComputedAsync.lex ComputedAsync.parse strict (script strict raw)
      JsProof.Test262.Classes.ComputedFlow.Success :=
  fun strict _ w =>
    (ComputedLiteral.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
