namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × TypedImmutableDataView.Program :=
  typedImmutableDataView% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedImmutableDataView.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedImmutableDataView.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedImmutableDataView.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedImmutableDataView.Pass strict (script strict raw) :=
  TypedImmutableDataView.verified bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w TypedImmutableDataView.lex TypedImmutableDataView.parse strict (script strict raw)
      ImmutableDataViewFile.Evidence :=
  fun strict _ w =>
    (ImmutableDataViewFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
