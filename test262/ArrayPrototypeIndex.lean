namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × ArrayPrototypeIndex.Program := arrayPrototypeIndexSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayPrototypeIndex.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayPrototypeIndex.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : ArrayPrototypeIndex.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayPrototypeIndex.Pass strict (script strict raw) :=
  ArrayPrototypeIndex.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ArrayPrototypeIndex.lexAll ArrayPrototypeIndex.parse strict (script strict raw) IndexLayout.Shadow :=
  fun strict _ w =>
    (IndexLayout.prototype_file (sys := JsProof.Flow.Linear.machine) (s := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
