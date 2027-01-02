namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ProxyRevoke.Tokens × ProxyRevoke.Program :=
  proxyRevokeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ProxyRevoke.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ProxyRevoke.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ProxyRevoke.verify proposal.2 = true := by kernel_rfl
theorem proved : ProxyRevoke.Pass true (script true raw) :=
  ProxyRevoke.passStrict bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ProxyRevoke.lexAll ProxyRevoke.source true (script true raw) ProxyRevocation.ForeignScript :=
  fun _ w => ((ProxyRevocation.file (sys := JsProof.Flow.Linear.machine) (initial := w)).mp proved).2

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
