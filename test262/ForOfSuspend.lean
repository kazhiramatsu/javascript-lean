namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ForOf.Tokens × ForOf.Suspend.Client :=
  forOfSuspend% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ForOf.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ForOf.Suspend.profile.read proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ForOf.Suspend.profile.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ForOf.Pass ForOf.Suspend.profile strict (script strict raw) :=
  ForOf.pass_both (d := ForOf.Suspend.profile) bind comment lex parse evaluated

theorem composed : ∀ strict, ForOfComposition.Pass ForOfSuspendComposition.profile strict (script strict raw) :=
  ForOfComposition.pass_both (d := ForOfSuspendComposition.profile) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
