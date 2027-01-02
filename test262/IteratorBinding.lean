namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorBinding.Program := iteratorBindingSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorBinding.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorBinding.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorBinding.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IteratorBinding.Pass strict (script strict raw) :=
  IteratorBinding.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorFactories.Exact strict (script strict raw) ∧
    ∀ (W : Type) (w : W), Accepted JsProof.Flow.Linear.machine w
      JsProof.Test262.IteratorBinding.lexAll JsProof.Test262.IteratorBinding.parse strict (script strict raw) (IteratorFactories.Plan false) :=
  fun strict => ⟨IteratorFactories.replay bind comment lex parse accepted strict,
    fun _ w => (IteratorFactories.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
