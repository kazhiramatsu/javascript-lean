namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedRABLocate.Staged.Certificate body :=
  typedRABLocateSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, TypedRABLocate.Staged.Pass strict (script strict raw) :=
  TypedRABLocate.Staged.passBoth proposal bind comment

theorem composed : ∀ strict, ResizeLocate.Typed.Pass strict (script strict raw) :=
  fun mode => ResizeLocate.Typed.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
