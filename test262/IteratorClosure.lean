namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorClosure.Program := iteratorClosureSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorClosure.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorClosure.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorClosure.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IteratorClosure.Pass strict (script strict raw) :=
  IteratorClosure.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w IteratorClosure.lexAll IteratorClosure.parse strict (script strict raw)
      IteratorClassFields.Complete :=
  fun strict _ w =>
    (IteratorClassFields.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
