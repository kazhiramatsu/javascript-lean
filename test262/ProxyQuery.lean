namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ProxyQuery.Tokens × ProxyQuery.Program :=
  proxyQuerySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ProxyQuery.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ProxyQuery.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ProxyQuery.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ProxyQuery.Pass false strict (script strict raw) :=
  ProxyQuery.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ProxyQuery.lexAll ProxyQuery.parse strict (script strict raw)
      (QueryView.Checked false) :=
  fun strict _ w =>
    (QueryView.file (sys := JsProof.Flow.Linear.machine) (first := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
