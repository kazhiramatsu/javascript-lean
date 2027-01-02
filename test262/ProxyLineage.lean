namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × ProxyLineage.Program := proxyLineageSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ProxyLineage.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ProxyLineage.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : ProxyLineage.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ProxyLineage.Pass strict (script strict raw) :=
  ProxyLineage.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ProxyLineage.lexAll ProxyLineage.parse strict (script strict raw) ProxyHierarchy.Checked :=
  fun strict _ w => (ProxyHierarchy.file (sys := JsProof.Flow.Linear.machine) (initial := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
