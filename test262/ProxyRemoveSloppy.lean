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
theorem evaluated : ProxyRemove.verify false proposal.2 = true := by kernel_rfl
theorem proved : ProxyRemove.Pass false (script false raw) :=
  ProxyRemove.passOne bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ProxyRemove.lexAll ProxyRemove.parse
      false (script false raw) (ProxyDelete.Checked false) :=
  fun _ w => (ProxyDelete.file (sys := JsProof.Flow.Linear.machine) (first := w)).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
