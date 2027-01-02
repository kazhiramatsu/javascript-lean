namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorTrap.Program := iteratorTrapSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorTrap.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorTrap.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorTrap.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IteratorTrap.Pass strict (script strict raw) :=
  IteratorTrap.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ strict, IteratorTrapVM.Exact strict (script strict raw) ∧
    ∀ (W : Type) (w : W), Accepted JsProof.Flow.Linear.machine w
      JsProof.Test262.IteratorTrap.lexAll JsProof.Test262.IteratorTrap.parse strict (script strict raw) (IteratorTrapVM.Plan false) :=
  fun strict => ⟨IteratorTrapVM.replay bind comment lex parse accepted strict,
    fun _ w => (IteratorTrapVM.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)⟩

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
