namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ProxyRemove.Tokens × ProxyRemove.Program :=
  proxyRemoveSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ProxyRemove.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ProxyRemove.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ProxyRemove.both proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ProxyRemove.Pass strict (script strict raw) :=
  ProxyRemove.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ProxyRemove.lexAll ProxyRemove.parse
      strict (script strict raw) (ProxyDelete.Checked strict) :=
  fun strict _ w => (ProxyDelete.file (sys := JsProof.Flow.Linear.machine) (first := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
