namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : CompoundMissing.Tokens × CompoundMissing.Program :=
  compoundMissingSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : CompoundMissing.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : CompoundMissing.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check true = true := by kernel_rfl
theorem proved : CompoundMissing.Pass true (script true raw) :=
  CompoundMissing.pass bind comment lex parse evaluated

theorem composed : CompoundMissingComposition.Pass true (script true raw) :=
  CompoundMissingComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
