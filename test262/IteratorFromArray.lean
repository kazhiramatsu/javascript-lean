namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorFrom.Tokens × IteratorFrom.Program :=
  iteratorFromArraySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorFrom.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorFrom.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.helpers = true := by kernel_rfl
theorem proved : ∀ strict, IteratorFrom.Pass true strict (script strict raw) :=
  IteratorFrom.passBoth (helpers := true) bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w IteratorFrom.lexAll IteratorFrom.parse strict (script strict raw)
      (FromClient.Complete true) :=
  fun strict _ w =>
    (FromClient.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
