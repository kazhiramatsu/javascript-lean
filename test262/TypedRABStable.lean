namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedRABStable.Staged.Certificate false body :=
  typedRABStableSnapshot% "plain" "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, TypedRABStable.Staged.Pass false strict (script strict raw) :=
  TypedRABStable.Staged.passBoth proposal bind comment

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
