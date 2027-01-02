namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorProps.Tokens × IteratorProps.Program :=
  iteratorDisposeMetadataSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorProps.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorProps.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.disposalHelpers = true := by kernel_rfl
theorem proved : ∀ strict, IteratorProps.Pass true true strict (script strict raw) :=
  IteratorProps.passBoth (draft := true) (helpers := true) bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w IteratorProps.lexAll IteratorProps.parse strict (script strict raw)
      (IteratorClients.Completed true true) :=
  fun strict _ w =>
    (IteratorClients.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
