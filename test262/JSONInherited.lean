namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONInherited.Program := jsonInheritedSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONInherited.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONInherited.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : JSONInherited.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, JSONInherited.Pass strict (script strict raw) :=
  JSONInherited.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      JSONInherited.lexAll JSONInherited.parse strict (script strict raw)
      JSONPrototypeFile.Inherited :=
  fun strict _ w => (JSONPrototypeFile.inherited JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
