namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : DeleteFinal.Tokens × DeleteFinal.Program :=
  deleteFinalStrictSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : DeleteFinal.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : DeleteFinal.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.strictOnly = true := by kernel_rfl
theorem proved : DeleteFinal.Pass true (script true raw) :=
  DeleteFinal.passStrict bind comment lex parse evaluated

theorem composed : DeleteComposition.Final.Pass true (script true raw) :=
  DeleteComposition.Final.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
