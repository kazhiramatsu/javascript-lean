namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorLive.Program := iteratorLiveSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorLive.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorLive.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorLive.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IteratorLive.Pass strict (script strict raw) :=
  IteratorLive.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorReplacement.Exact strict (script strict raw) ∧
    ∀ (W : Type) (w : W), Accepted JsProof.Flow.Linear.machine w
      JsProof.Test262.IteratorLive.lexAll JsProof.Test262.IteratorLive.parse strict (script strict raw) (IteratorReplacement.Plan false) :=
  fun strict => ⟨IteratorReplacement.replay bind comment lex parse accepted strict,
    fun _ w => (IteratorReplacement.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
