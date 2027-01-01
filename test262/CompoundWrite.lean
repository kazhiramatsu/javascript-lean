namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : CompoundWrite.Tokens × CompoundWrite.Program :=
  compoundWriteSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : CompoundWrite.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : CompoundWrite.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : CompoundWrite.Pass true (script true raw) :=
  CompoundWrite.pass bind comment lex parse evaluated

theorem composed : CompoundWriteComposition.Pass true (script true raw) :=
  CompoundWriteComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
