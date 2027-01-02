namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × GlobalIdentity.Program :=
  globalIdentity% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GlobalIdentity.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : GlobalIdentity.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : GlobalIdentity.approved false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, GlobalIdentity.Pass false strict (script strict raw) :=
  fun strict => GlobalIdentity.verified bind comment lex parse evaluated strict (by intro h; cases h)

theorem composed : ∀ strict, GlobalIdentityComposition.Pass false strict (script strict raw) :=
  fun mode => GlobalIdentityComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
