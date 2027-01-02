namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedSortResize.Staged.Certificate body :=
  typedSortResizeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, TypedSortResize.Staged.Pass strict (script strict raw) :=
  TypedSortResize.Staged.passBoth proposal bind comment

theorem composed : ∀ strict, TypedSortResizeComposition.Pass strict (script strict raw) :=
  fun mode => TypedSortResizeComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
