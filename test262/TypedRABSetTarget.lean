namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedRABSetTarget.Staged.Certificate body :=
  typedRABSetTargetSnapshot% "Case0.body"

theorem bind : raw = header ++ body := typedRABSetTargetBind% "Case0"
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, TypedRABSetTarget.Staged.Pass strict (script strict raw) :=
  TypedRABSetTarget.Staged.passBoth proposal bind comment

theorem composed : ∀ strict, ResizeSetTarget.VerifiedPass strict (script strict raw) :=
  ResizeSetTarget.verifiedBoth proposal bind comment

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
