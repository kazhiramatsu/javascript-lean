namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedRABSetSource.Staged.Certificate body :=
  typedRABSetSourceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, TypedRABSetSource.Staged.Pass strict (script strict raw) :=
  TypedRABSetSource.Staged.passBoth proposal bind comment

theorem composed : ∀ strict, ResizeSetSource.VerifiedPass strict (script strict raw) :=
  ResizeSetSource.verifiedBoth proposal bind comment

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
