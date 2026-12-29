namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedRABCopy.Staged.Certificate body :=
  typedRABCopySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, TypedRABCopy.Staged.Pass strict (script strict raw) :=
  TypedRABCopy.Staged.passBoth proposal bind comment

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
