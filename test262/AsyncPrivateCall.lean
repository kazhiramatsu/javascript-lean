namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncPrivateCall.Tokens × AsyncPrivateCall.Program :=
  asyncPrivateCall% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncPrivateCall.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncPrivateCall.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncPrivateCall.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncPrivateCall.Pass strict (script strict raw) :=
  AsyncPrivateCall.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AsyncPrivateCall.lex AsyncPrivateCall.parse strict (script strict raw) (PrivateMethod.Result w) :=
  fun strict _ w =>
    (PrivateMethod.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
