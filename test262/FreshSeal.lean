namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × FreshSeal.Invocation := freshSealSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : FreshSeal.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : FreshSeal.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : FreshSeal.check SEAL_DYNAMIC proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, FreshSeal.Pass SEAL_DYNAMIC strict (script strict raw) :=
  FreshSeal.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      FreshSeal.lexAll FreshSeal.parse strict (script strict raw)
      (SealedFresh.Checked SEAL_DYNAMIC) :=
  fun strict _ w => (SealedFresh.file (sys := JsProof.Flow.Linear.machine) (start := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
