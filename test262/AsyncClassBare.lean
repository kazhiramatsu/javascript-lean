namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncClassBare.Tokens × AsyncClassBare.File := asyncClassBareSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncClassAll.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncClassBare.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, AsyncClassBare.Pass strict (script strict raw) :=
  AsyncClassBare.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AsyncClassAll.lexAll AsyncClassBare.parse strict (script strict raw) BareClient.Result :=
  fun strict _ w =>
    (BareClient.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
