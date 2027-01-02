namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorInputs.Program := iteratorInputsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorInputs.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorInputs.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorInputs.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IteratorInputs.Pass strict (script strict raw) :=
  IteratorInputs.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorInputVM.Exact strict (script strict raw) ∧
    ∀ (W : Type) (w : W), Accepted JsProof.Flow.Linear.machine w
      IteratorInputs.lexAll IteratorInputs.parse strict (script strict raw) IteratorInputVM.Original :=
  fun strict => ⟨IteratorInputVM.replay bind comment lex parse accepted strict,
    fun _ w => (IteratorInputVM.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
