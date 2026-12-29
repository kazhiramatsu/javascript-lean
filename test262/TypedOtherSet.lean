namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedOtherSet.Input × TypedOtherSet.Program :=
  typedOtherSetSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem bound : body = proposal.1.raw := by kernel_rfl
theorem parse : TypedOtherSet.parse proposal.1.tokens = some proposal.2 := by kernel_rfl
theorem evaluated : TypedOtherSet.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedOtherSet.Pass strict (script strict raw) :=
  TypedOtherSet.passBoth (x := proposal.1) bind comment bound parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
