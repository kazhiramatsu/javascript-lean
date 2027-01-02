namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ResourceStack.Tokens × ResourceStack.Program := resourceStackSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ResourceStack.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ResourceStack.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ResourceStack.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ResourceStack.Pass strict (script strict raw) :=
  ResourceStack.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, Disposable.Source strict (script strict raw) :=
  fun strict => Disposable.file.mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
