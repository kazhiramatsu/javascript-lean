namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Delete.Tokens × Delete.Program :=
  deleteReferenceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Delete.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Delete.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
def innerMessage := "__REGISTERED_CONSTRUCTOR_MESSAGE__"
def message := "__REGISTERED_ASSERTION_MESSAGE__"
theorem diagnostic : DeleteRedirect.check proposal.2 innerMessage message = true := by kernel_rfl

theorem proved : ∀ strict, Delete.Pass strict (script strict raw) ∧
    DeleteRedirect.Counterfactual strict (script strict raw) innerMessage message := fun strict =>
  ⟨Delete.passBoth bind comment lex parse evaluated strict,
    DeleteRedirect.alternative bind comment lex parse evaluated diagnostic strict⟩

theorem composed : ∀ strict, DeleteComposition.Reference.Pass strict (script strict raw) :=
  fun mode => DeleteComposition.Reference.pass_iff.mpr (proved mode).1

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
