namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : PromiseIdentity.Tokens × PromiseIdentity.File := promiseIdentitySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : PromiseIdentity.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : PromiseIdentity.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, PromiseIdentity.Pass strict (script strict raw) :=
  PromiseIdentity.pass bind comment lex parse evaluated

theorem composed : ∀ strict, PromiseIdentityComposition.Pass strict (script strict raw) :=
  fun mode => PromiseIdentityComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
