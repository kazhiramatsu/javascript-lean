namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedImmutableAtomic.Tokens × TypedImmutableAtomic.Program :=
  typedImmutableAtomicSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedImmutableAtomic.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedImmutableAtomic.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedImmutableAtomic.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedImmutableAtomic.Pass strict (script strict raw) :=
  TypedImmutableAtomic.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w TypedImmutableAtomic.lexAll TypedImmutableAtomic.parse strict (script strict raw)
      ImmutableAtomicFile.Evidence :=
  fun strict _ w =>
    (ImmutableAtomicFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
