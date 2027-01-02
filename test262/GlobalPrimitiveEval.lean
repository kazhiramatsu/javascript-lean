namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × GlobalPrimitive.Program :=
  globalPrimitive% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GlobalPrimitive.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : GlobalPrimitive.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : GlobalPrimitive.approved .direct proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, GlobalPrimitive.Pass .direct strict (script strict raw) :=
  fun strict => GlobalPrimitive.verified bind comment lex parse evaluated strict rfl

theorem composed : ∀ strict, GlobalPrimitiveComposition.Pass .direct strict (script strict raw) :=
  fun mode => GlobalPrimitiveComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
