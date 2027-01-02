namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ProxyForward.Tokens × ProxyForward.Program :=
  proxyForwardSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ProxyForward.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ProxyForward.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ProxyForward.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ProxyForward.Pass strict (script strict raw) :=
  ProxyForward.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ProxyForward.lexAll ProxyForward.parse strict (script strict raw)
      ProxyActive.Checked :=
  fun strict _ w =>
    (ProxyActive.file (sys := JsProof.Flow.Linear.machine) (first := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
