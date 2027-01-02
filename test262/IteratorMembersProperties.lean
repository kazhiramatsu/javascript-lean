namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorMembers.Tokens × IteratorMembers.Program :=
  iteratorMembersPropertiesSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorMembers.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorMembers.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.helpers = true := by kernel_rfl
theorem proved : ∀ strict, IteratorMembers.Pass true strict (script strict raw) :=
  IteratorMembers.passBoth (helpers := true) bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w IteratorMembers.lexAll IteratorMembers.parse strict (script strict raw)
      (IteratorMembersClient.Tested true) :=
  fun strict _ w =>
    (IteratorMembersClient.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
