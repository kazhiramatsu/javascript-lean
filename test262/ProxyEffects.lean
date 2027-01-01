namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def required : Destructuring.Write.Modes := .REQUIRED
def proposal : ProxyEffects.Tokens × ProxyEffects.Program :=
  proxyEffectsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ProxyEffects.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ProxyEffects.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ProxyEffects.check required proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, required.includes strict = true → ProxyEffects.Pass strict (script strict raw) :=
  ProxyEffects.pass bind comment lex parse evaluated

theorem composed : ∀ strict, required.includes strict = true → ProxyEffects.EffectsFlow.Pass strict (script strict raw) :=
  fun mode allowed => ProxyEffects.EffectsFlow.pass_iff.mpr (proved mode allowed)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
