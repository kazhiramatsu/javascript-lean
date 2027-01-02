namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorResizeCallback.Staged.Certificate body :=
  iteratorResizeCallbackSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, IteratorResizeCallback.Staged.Pass strict (script strict raw) :=
  IteratorResizeCallback.Staged.passBoth proposal bind comment

theorem composed : ∀ strict, IteratorResizeCallbackComposition.Pass strict (script strict raw) :=
  fun mode => IteratorResizeCallbackComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
