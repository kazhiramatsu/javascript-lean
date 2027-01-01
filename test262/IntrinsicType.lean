namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntrinsicType.Tokens × IntrinsicType.Program :=
  intrinsicTypeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntrinsicType.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntrinsicType.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, IntrinsicType.Pass strict (script strict raw) :=
  IntrinsicType.pass bind comment lex parse evaluated

theorem composed : ∀ strict, IntrinsicTypeComposition.Pass strict (script strict raw) :=
  fun mode => IntrinsicTypeComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
