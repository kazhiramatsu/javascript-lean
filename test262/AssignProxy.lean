namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Source.Tokens × List ProxyAssignments.Statement := assignProxySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ProxyAssignments.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ProxyAssignments.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ProxyAssignments.check false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ProxyAssignments.Pass false strict (script strict raw) :=
  ProxyAssignments.pass false bind comment lex parse (by intro e; cases e) evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ProxyAssignments.lexAll ProxyAssignments.parse strict (script strict raw)
      (ProxyCopy.Checked false) :=
  fun strict _ w =>
    (ProxyCopy.file (sys := JsProof.Flow.Linear.machine) (first := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
