namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedRangeReturn.Tokens × TypedRangeReturn.Program :=
  typedRangeReturnSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedRangeReturn.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedRangeReturn.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedRangeReturn.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedRangeReturn.Pass strict (script strict raw) :=
  TypedRangeReturn.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedRangeReturnComposition.Pass strict (script strict raw) :=
  fun mode => TypedRangeReturnComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
