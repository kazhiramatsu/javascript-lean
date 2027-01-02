namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONStringProxy.Program := jsonStringProxySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONStringProxy.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONStringProxy.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : JSONStringProxy.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, JSONStringProxy.Pass strict (script strict raw) :=
  JSONStringProxy.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      JSONStringProxy.lexAll JSONStringProxy.parse strict (script strict raw)
      JSONProxyFile.Evidence :=
  fun strict _ w => (JSONProxyFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
