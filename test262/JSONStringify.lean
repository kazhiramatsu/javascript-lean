namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONStringify.Program := jsonStringifySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONStringify.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONStringify.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : JSONStringify.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, JSONStringify.Pass strict (script strict raw) :=
  JSONStringify.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      JSONStringify.lexAll JSONStringify.parse strict (script strict raw)
      JSONStringifyFile.Evidence :=
  fun strict _ w => (JSONStringifyFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
