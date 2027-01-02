namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedInPlaceLength.Tokens × TypedInPlaceLength.Program :=
  typedReverseLengthSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedInPlaceLength.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedInPlaceLength.parse .reverse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedInPlaceLength.verify .reverse proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedInPlaceLength.Pass .reverse strict (script strict raw) :=
  TypedInPlaceLength.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedInPlaceLengthComposition.Pass .reverse strict (script strict raw) :=
  fun mode => TypedInPlaceLengthComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
