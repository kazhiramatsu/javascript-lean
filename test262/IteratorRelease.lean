namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorRelease.Program := iteratorReleaseSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorRelease.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorRelease.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorRelease.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IteratorRelease.Pass strict (script strict raw) :=
  IteratorRelease.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorFinalizers.Exact strict (script strict raw) ∧
    ∀ (W : Type) (w : W), Accepted JsProof.Flow.Linear.machine w
      JsProof.Test262.IteratorRelease.lexAll JsProof.Test262.IteratorRelease.parse strict (script strict raw) (IteratorFinalizers.Plan false) :=
  fun strict => ⟨IteratorFinalizers.replay bind comment lex parse accepted strict,
    fun _ w => (IteratorFinalizers.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
