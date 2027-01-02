namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : KeyedGroup.Tokens × KeyedGroup.Program :=
  keyedGroupStrictSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : KeyedGroup.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : KeyedGroup.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.strictOnly = true := by kernel_rfl
theorem proved : KeyedGroup.Pass .strictOnly true (script true raw) :=
  KeyedGroup.passStrict bind comment lex parse evaluated

theorem composed : KeyedGroupComposition.Pass .strictOnly true (script true raw) :=
  KeyedGroupComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
