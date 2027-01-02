namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ProxyDelegate.Tokens × ProxyDelegate.Program :=
  proxyDelegateSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ProxyDelegate.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ProxyDelegate.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ProxyDelegate.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ProxyDelegate.Pass false strict (script strict raw) :=
  ProxyDelegate.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, ProxyDelegated.Enforced false strict (script strict raw) ∧
    ∀ (W : Type) (w : W), Accepted JsProof.Flow.Linear.machine w
      ProxyDelegate.lexAll ProxyDelegate.parse strict (script strict raw) (ProxyDelegated.Checked false) :=
  fun strict => ⟨ProxyDelegated.strengthen bind comment lex parse evaluated (by kernel_rfl) strict,
    fun _ w => (ProxyDelegated.file (sys := JsProof.Flow.Linear.machine) (initial := w)).mp (proved strict)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
