namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedRABLength.Tokens × TypedRABLength.Program :=
  typedRABLengthSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedRABLength.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedRABLength.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedRABLength.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedRABLength.Pass strict (script strict raw) :=
  TypedRABLength.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, ResizeLength.Pass strict (script strict raw) :=
  fun mode => ResizeLength.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
