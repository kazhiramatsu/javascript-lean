namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ClassFieldTrap.Tokens × ClassFieldTrap.Program :=
  classFieldTrapStrictSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ClassFieldTrap.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ClassFieldTrap.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.accept .frozen = true := by kernel_rfl
theorem proved : ClassFieldTrap.Pass .frozen true (script true raw) :=
  ClassFieldTrap.passBoth (mode := .frozen) bind comment lex parse evaluated true

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
