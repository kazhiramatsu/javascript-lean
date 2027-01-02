namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorAdapt.Program := iteratorAdaptSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorAdapt.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorAdapt.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorAdapt.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IteratorAdapt.Pass strict (script strict raw) :=
  IteratorAdapt.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorAdapters.Exact strict (script strict raw) ∧
    ∀ (W : Type) (w : W), Accepted JsProof.Flow.Linear.machine w
      JsProof.Test262.IteratorAdapt.lexAll JsProof.Test262.IteratorAdapt.parse strict (script strict raw) (IteratorAdapters.Plan false) :=
  fun strict => ⟨IteratorAdapters.replay bind comment lex parse accepted strict,
    fun _ w => (IteratorAdapters.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
