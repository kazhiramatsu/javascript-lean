namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : WithScope.Tokens × WithScope.Program :=
  withScopeTailSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : WithScope.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : WithScope.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : WithScopeTail.check proposal.2 = true := by kernel_rfl
theorem proved : WithScopeTail.Pass false (script false raw) :=
  WithScopeTail.pass bind comment lex parse evaluated

theorem composed : WithScopeTailComposition.Pass false (script false raw) :=
  WithScopeTailComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
