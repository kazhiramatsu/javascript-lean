namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorLimits.Program := iteratorLimitsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorLimits.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorLimits.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorLimits.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IteratorLimits.Pass strict (script strict raw) :=
  IteratorLimits.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorBudget.Exact strict (script strict raw) ∧
    ∀ (W : Type) (w : W), Accepted JsProof.Flow.Linear.machine w
      JsProof.Test262.IteratorLimits.lexAll JsProof.Test262.IteratorLimits.parse strict (script strict raw) IteratorBudget.Original :=
  fun strict => ⟨IteratorBudget.replay bind comment lex parse accepted strict,
    fun _ w => (IteratorBudget.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
