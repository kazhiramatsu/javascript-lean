namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayInherited.Tokens × ArrayInherited.Program :=
  arrayInheritedSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayInherited.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayInherited.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayInherited.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayInherited.Pass false strict (script strict raw) :=
  ArrayInherited.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
