namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorInnerThrow.Program := iteratorInnerThrowSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorInnerThrow.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorInnerThrow.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorInnerThrow.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IteratorInnerThrow.Pass strict (script strict raw) :=
  IteratorInnerThrow.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorThrown.Exact strict (script strict raw) ∧
    ∀ (W : Type) (w : W), Accepted JsProof.Flow.Linear.machine w
      JsProof.Test262.IteratorInnerThrow.lexAll JsProof.Test262.IteratorInnerThrow.parse strict (script strict raw) (IteratorThrown.Plan false) :=
  fun strict => ⟨IteratorThrown.replay bind comment lex parse accepted strict,
    fun _ w => (IteratorThrown.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
