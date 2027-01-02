namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedOwnInfinity.Tokens × TypedOwnInfinity.Program :=
  typedOwnInfinitySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedOwnInfinity.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedOwnInfinity.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedOwnInfinity.verify proposal.2 = true := by kernel_rfl
theorem proved : TypedOwnInfinity.Pass (script false raw) :=
  TypedOwnInfinity.pass bind comment lex parse evaluated

theorem composed : TypedOwnInfinityComposition.Pass (script false raw) :=
  TypedOwnInfinityComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
