namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ForOf.Tokens × ForOf.Using.Program :=
  forOfUsingDraft% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncFromSync.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ForOf.Using.parse .ordinary proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ForOf.Using.check .ordinary proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ForOf.Using.Pass .ordinary strict (script strict raw) :=
  ForOf.Using.pass_both (g := .ordinary) (by decide) bind comment lex parse evaluated

theorem composed : ∀ strict, ForOfUsingComposition.Pass .ordinary strict (script strict raw) :=
  fun mode => ForOfUsingComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
